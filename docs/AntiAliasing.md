# Alias Analysis for Imperative Code

## 1. Where it sits in the pipeline

Stainless is a verifier for a subset of Scala. Internally it lowers programs
through a chain of extraction phases. The default imperative pipeline
(`imperative/package.scala`, `defaultImperative`) uses a heap approximation.

```
SameAsLowering → EffectElaboration → EffectsCheck → FunctionRewrite
               → OperandHoisting → AssignmentRewrite → ReturnElimination
               → ImperativeCodeElimination → ImperativeCleanup
```

The translation represents mutable objects by functional values. If two live
paths reach the same object, a write through either path must be visible through
both. `AssignmentRewrite` uses the heap approximation to find the paths and
rebuild their values (§2). [Heap approximation (#1841)](https://github.com/epfl-lara/stainless/pull/1841)

`--old-aliasing` selects the earlier pipeline. Its `AntiAliasing` phase is
described in §§3–7.

```
SameAsLowering → EffectElaboration → AntiAliasing → ReturnElimination
               → ImperativeCodeElimination → ImperativeCleanup
```

`--full-imperative` selects the dynamic-frames pipeline, which uses an explicit
heap for shared mutable state.

## 2. The heap approximation used by default

### 2.1 A binding keeps the object it read

`HeapApproximationGraph` gives each expression occurrence a program point.
`HeapApproximationAnalysis` computes a heap at each point, including pending
expression results that a later point will consume. The heap distinguishes three
things (`HeapApproximation.scala`).

- A *holder* is a variable or a slot of an object (field, tuple component,
  array index or map key).
- A *location* for a mutable reference identifies one object whenever that
  reference exists on an execution. Two holders that point to the same
  ordinary location therefore share an object even if the analysis has
  several possible values for the location. A loop's opaque location can
  stand for several objects (§2.2).
- A *value* describes an object created by an expression or the original
  contents of a slot. Allocations are identified by the expression instance
  and its call and loop context, so two evaluations at different call sites
  can produce distinct objects even with identical constructor arguments.

`refineSlotSelect` creates the original location lazily when it first needs
the contents of an unassigned slot. A read of a slot that points to a single
location shares that location. Rebinding a `var` or assigning to a slot
changes what that holder points to and leaves existing references to its
former contents intact. Consider `case class Box(var x: BigInt)` and
`case class Holder(var b: Box)`.

```scala
val y = h.b
if (c) h.b = Box(1)
y.x = 2
```

`y` still points to the original box. The mutation updates `y` on both
branches and refreshes `h.b` only when `!c`. `CallerAlias.scala` under
`frontends/benchmarks/imperative/valid/` exercises the same rule when the
replacement happens in a callee.

### 2.2 Joins, scope and loops

- **Conditions describe choices already made.** `refineIf` keeps the two
  branches' references under opposite conditions when they differ. Later
  refreshes must test the same choice. `OperandHoisting` binds a condition
  that depends on mutable state to a fresh `val` before entering the branch.
  A class test on a binding that keeps its object can be reused because the
  object's class stays the same during mutation.
- **A cast preserves identity.** For a mutable match, `OperandHoisting`
  builds an `if` chain with pattern binders defined by selections from the
  scrutinee. A successful cast shares the operand's location. Any narrowing
  of that location must retain every value that can have the target type,
  including a common subclass of two traits. See `refineAsInstanceOf` and
  `frontends/benchmarks/imperative/valid/CastSharedLocation.scala`.
- **Scope and liveness have different jobs.** When a guard goes out of
  scope, the heap keeps the union of its alternatives. An indexed slot whose
  key goes out of scope can be dropped only when its contents have no surviving
  path outside the slots being dropped. A variable with no later source read
  can still be needed to name a collection used to refresh a live alias.
  Pending results also keep their objects alive. See `withHeap` and `prune`.
- **Normalisation preserves observable sharing.** `normalize` merges
  alternatives that are closed trees and retains the shape common to them.
  `isClosed` checks that no other holder or pending result reaches into the
  region and that the region does not reach back to its root. This allows a
  later write to rebuild the object through its sole holder. An alternative
  with an outside alias must remain distinguishable.
- **Loops account for allocations from earlier iterations.** `refineWhile`
  joins the entry heap with the previous approximation and the back-edge heap.
  It ages the objects created by the loop and collapses repeated levels of a
  site reached by the same set of variables. When the levels represent
  different objects, the opaque location preserves what may be reachable
  through them and prevents a rewrite that would need their individual paths.
  This bounds the number of levels the fixpoint must track at each site and
  replaces the former `--heap-max-changes` cutoff.
  [Heap normal form (#2021)](https://github.com/epfl-lara/stainless/pull/2021)

### 2.3 The contract between a function and its caller

`EffectsCheck` checks purity, specifications and type-parameter mutability.
`FunctionRewrite` uses `EffectsAnalyzer` to select the parameters a named
function can mutate. The rewritten result consists of their updated values in
parameter order, followed by the original result. Higher-order function types
allow effects on all their mutable parameters. A postcondition reads the
updated components for mutated parameters and the incoming values for `old`.
At a call, the generated write backs return the updated values to the argument
paths, and `AssignmentRewrite` refreshes their aliases.

A write back must affect the object actually passed to the call.
`FunctionRewrite` binds arguments in evaluation order when an argument has
effects, and `OperandHoisting` saves changing indices and keys for the write
backs. The bindings for an index must cover the expression that consumes the
result of the read. For example, `a(i)(j)` needs the bindings for `a(i)` in
scope through the outer selection. [Nested array reads (#2056)](https://github.com/epfl-lara/stainless/pull/2056)

- **Entry assumes disjoint trees.** The standalone heap for a function starts
  with distinct mutable parameters. Where `ensureDistinctArguments` checks
  this assumption, it examines transitive reachability. Two arguments must
  have disjoint mutable objects, and each argument must reach a tree with no
  cycles, shared descendants or opaque regions. The check runs for named
  top-level calls with parameter effects or no body, and for local and
  higher-order calls. For local calls it also checks the mutable captures.
- **An entered call follows the actual objects.** For a known non-recursive
  callee with a mutable rewritten result, `refineCall` maps the formal
  parameters to the caller's locations. It translates indices and surviving
  conditions back to the caller, forgets guards that depend on callee locals
  or unstable arguments, and relocates new allocations to the call site.
  The write back uses information from both sides of the call to refresh
  outside aliases of objects inside the argument. An object removed from the
  argument can keep its old copy if the call left its contents unchanged.
- **A summarized result must be representable by disjoint trees.** Calls
  without an entered body are modeled with a fresh result of unknown shape.
  `ensureOpaque` checks the exits of recursive functions and lambdas. The
  result and updated parameters must form disjoint trees, and the returned
  result must be disjoint from unmutated inputs. A bodyless function is
  assumed to satisfy this contract. A recursive function can detach and
  return a subtree if it no longer shares the subtree with what remains
  of the argument (`imperative/valid/RecursiveDetach.scala`). An outside
  alias into an argument updated by a summarized call is rejected when
  the rewrite cannot recover its value.
- **Captured values must stay valid.** A lambda cannot mutate captured state.
  `AssignmentRewrite` also checks whether a captured value would become stale
  through a later assignment or refresh. `EffectsCheck` checks for reads of
  mutable state in lambdas that may outlive the function. Reading an immutable
  `val` field of a captured object is safe across a refresh of that object.
  A non-recursive local function can mutate a captured object, in which case
  `captureRefreshes` refreshes paths to it at the call site.

### 2.4 When a refresh is justified

`mutationRefreshes` rebuilds the receiver, then walks backwards from the
mutated object and its location to the live variable paths that reach it. An
exact shared location can justify a refresh even if the value at that location
is ambiguous. Otherwise the rewrite needs guards that determine when the
receiver and the alias path point to the same object. The analysis tests guard
disjointness by looking for opposite choices on the same condition. If a
path has ambiguous steps under its guard, or runs through an opaque location
or hidden collection element, the analysis can reject the mutation
(`AmbiguousHolder.scala` and `LoopChainAlias.scala` in
`frontends/benchmarks/extraction/invalid/`).

The heap identifies collection slots by their index expressions. A rewrite
that relies on two slots being different needs the expressions to evaluate
to different keys. `updateAssertions` emits *distinct collection indices*
verification conditions when the contents of another slot are reachable
through a path that bypasses that slot, including through another slot of
the same collection. A write of the same object under an alias path's
condition preserves that alias even when the keys coincide. At a call that
writes back effects, `argumentAssertions` emits the conditions when paths to
mutable arguments start from the same variable and first diverge at a
collection index. A refresh can
also re-read other bound elements from a rebuilt collection so it observes
the write when the indices are equal.
See `imperative/invalid/CallsEqualIndicesWrong.scala` for a failed index check.

`updated` and `duplicate` can create a fresh collection while sharing mutable
elements with the source. The heap records that sharing with `HeapElements`.
It can forget an inherited element set when the surviving collection is its
sole owner and each old element is either overwritten at the same index or
closed and free of opaque locations. Otherwise an access can be rejected if
the paths to a shared element cannot be reconstructed. Compare
`imperative/valid/UpdatedSameIndexBound.scala` and
`extraction/invalid/DuplicateBound.scala`.

For `Array.fill`, `ensureFreshDefault` checks that evaluating a mutable
default does not reuse an object reachable from an existing holder. Otherwise
different positions could all hold the same object.

## 3. The memory model of `AntiAliasing`

`core/src/main/scala/stainless/extraction/imperative/AntiAliasing.scala`

The phase combines two jobs.

1. **Checks** the program for forbidden aliasing patterns and rejects them
   (via `MalformedStainlessCode` / `ImperativeEliminationException`).
2. **Rewrites** every function so that its side effects on parameters are
   returned as extra tuple components, and every call site is reshaped to
   thread the new values back through all known aliases.

The phase mixes in `EffectsAnalyzer`, `EffectsChecker` and `GhostChecker`.

`AntiAliasing` uses *value semantics* with controlled sharing.

- An immutable type behaves as a pure value. Copying it is free.
- A mutable type (= contains a `var` field reachable through its fields, or is
  `Array`, `MutableMap`, `AnyType`, etc. — see
  `SymbolOps.scala`, `isMutableType`) is treated as if held by *one* name at
  a time. Multiple live names may *look at* the same object only through
  paths that the analyser can statically track.

`EffectsAnalyzer.scala` describes what a variable refers to using three
nested concepts.

- `Accessor` — a single field/index step, such as
  `ADTFieldAccessor`, `ClassFieldAccessor`, `TupleFieldAccessor`,
  `ArrayAccessor(idx)`, `MutableMapAccessor(idx)`, `UnknownArrayAccessor`.
- `Path` — a sequence of accessors with `maybePrefixOf` /
  `definitelyPrefixOf` for aliasing reasoning.
- `Target(receiver: Variable, condition: Option[Expr], path: Path)` —
  "the cell reached from `receiver` through `path`, when `condition` holds".
  Conditions appear because a path may depend on an `if`/`match`
  (e.g. `val x = if (b) a1 else a2` gives two conditional targets).

Using a stored target later requires its path to still reach the object that
the binding originally read. Replacement of a slot on the path can break
that correspondence.

`EffectsAnalyzer.scala` defines three kinds of effects.

- `ReplacementEffect(receiver, path)` — `receiver.path` is fully overwritten
  (e.g. `r.lhs = newRef`).
- `ModifyingEffect(receiver, path)` — something *deeper* than `receiver.path`
  is mutated (e.g. `r.lhs.x = v`).
- `CombinedEffect` — both kinds at the same target.

`getTargets(expr, kind, path)` computes the receivers and paths affected by
a mutation through the result of `expr`. When it cannot compute the targets
precisely, it throws `MalformedStainlessCode`. The caller can fall back to a
coarser strategy or reject the program.

## 4. The `AntiAliasing` transformation, at a glance

For every `FunDef` in the program, `extractFunction` does the following.

1. `checkGhost(fd)` and `checkEffects(fd)` — see §6 for what the latter
   forbids.
2. Compute `aliasedParams` = parameters of `fd` that the function may
   mutate (`getAliasedParams` in `EffectsAnalyzer.scala`).
3. Compute the new return type with `getReturnType`. It has an updated copy
   of each mutated parameter, in parameter order, followed by the original
   result. The type is a dependent tuple if the original result type refers
   to the updated parameters.
4. Rewrite the body with `makeSideEffectsExplicit`, which walks the AST and
   turns every mutation into an assignment to a local `var` shadowing the
   parameter, and every call into an unpacking-and-rebinding sequence.

### 4.1 Signature rewrite

```scala
def modifyLhs(rr: RefRef, v: Int): Unit = { rr.lhs.x = v; rr.lhs.y = v }
```

The rewritten function returns the updated `RefRef` with the result.

```scala
def modifyLhs(rr: RefRef, v: Int): (RefRef, Unit) =
  (RefRef(Ref(v, v), rr.rhs), ())
```

Inside the body, `rr` is shadowed by a fresh `var rr` initialised from the
parameter (`updateFunction`). Every `rr.lhs.x = v` becomes
`rr = RefRef(Ref(v, rr.lhs.y), rr.rhs)` (functional copy update built by
`updatedTarget`).

Postconditions are likewise rewritten: `old(rr)` is replaced with the
original parameter, `rr` in the post-condition refers to the relevant tuple
component of the new return value.

### 4.2 Call-site rewrite

At a call `modifyLhs(testRR, 123)`, `mapApplication` inserts assignments for
the updated argument and its aliases.

```scala
val res = modifyLhs(testRR, 123)
testRR = res._1          // primary target assignment
// + assignments refreshing every known alias of testRR
res._2                   // the original return value
```

The interesting part is computing **which other names need refreshing**. The
environment carried during the walk is

```scala
type Environment = (Set[ValDef], Map[ValDef, Set[Target]], Map[Identifier, LocalFunDef])
```

i.e. for every binding of mutable type the phase remembers the set of
`Target`s it currently aliases (possibly conditional). After a call, any
binding whose target overlaps with what was modified is reassigned from the
freshly returned copy.

`mapApplication` chooses a rewrite based on whether it can compute the
argument's targets.

- **Success regime**: if the argument's targets can be computed
  precisely (`ModifyingEffect(vd, Path.empty).on(arg)` succeeds), the call's
  effects can be lifted directly: assign the returned copy to the *primary
  targets* (the variables the arg aliases) and refresh their aliases.
- **Failure regime**: if precise targets cannot be computed for the
  argument (e.g. `modifyLhs(RefRef(lhsAlias, rhsAlias), 123)` where the
  constructed `RefRef` is fresh but its fields are aliases), the phase falls
  back to applying each *individual* effect of the callee on the argument
  expression. This rebuilds the receiver field-by-field rather than reusing
  the returned tuple component.

The worked examples in `mapApplication` show both regimes. The argument's
primary assignments must precede alias refreshes, which read those updated
values. When using the callee's precise effects, a replacement on `rr.lhs`
refreshes aliases of proper prefixes of that path. A binding to the old
`rr.lhs` keeps its value at that write.

### 4.3 Other constructs

- `Let(vd, e, b)` where `vd` is mutable is the trickiest case. See §5.
- `LetVar(vd, e, b)` where `vd` is mutable is *forbidden* by `EffectsChecker`
  for source bindings. The rewriter also handles its own `LetVar` bindings
  of mutable type.
- `FieldAssignment`, `ArrayUpdate`, `MutableMapUpdate`: become assignments to
  the *primary targets* obtained via `getDirectTargetsDealiased`, plus
  alias-refresh assignments (`updatedTargetsAndAliases`).
- `Swap` / `CellSwap`: rewritten to a temporary plus two updates on the two
  targets. The array swap indices must be referentially transparent.
- `Lambda`: captured mutable variables are *forbidden*
  (`"Illegal capturing of variables with mutable type"`). Only the mutable
  *parameters* of the lambda may be modified. The lambda's body is rewritten
  in the same way as a function body (return tuple including updated mutable
  params).
- `FunctionType` / `PiType`: rewritten by `makeFunctionTypeExplicit`
  so that the *type* of a higher-order parameter advertises the
  same tuple-of-updates return shape.

### 4.4 Pre-normalisation

Before `makeSideEffectsExplicit` runs, `normalizer` simplifies the expression
shapes the target computation must handle.

- Hoists blocks out of expression positions
  (`f({stmt; e1}, {stmt; e2})` → `stmt; val e1' = e1; stmt; val e2' = e2; f(e1', e2')`).
- Binds non-referentially-transparent array/map indices to fresh vals so
  that the syntactic target `arr(i)` stays meaningful after `i` is mutated.
- Binds the receiver of an assignment when it is a non-trivial expression
  (`(if (cond) box1 else box2).value = 1234` →
  `val targetBound = if (cond) box1 else box2; targetBound.value = 1234`).
- For pattern matches, rebinds each pattern-bound mutable variable to a
  `scrut.asInstanceOf[C].fieldᵢ` so its target ties back to the scrutinee.

## 5. The `Let` of mutable type — the most subtle case

`Let(vd, e, b)` where `vd: T` and `T` is mutable is where aliasing decisions
are concentrated. The behaviour branches on whether
`getAllTargetsDealiased(e, env)` succeeds.

### 5.1 Targets computed precisely (`Some(targets)`)

The target set depends on how `e` obtains its result.

1. `e` is a *fresh* expression (e.g. `Ref(1, 2)`). `targets` is empty. The
   phase introduces a new abstract target `Target(vd, None, Path.empty)`
   meaning "vd points to a brand-new cell, distinct from every other live
   target".
2. `e` is a *precise alias* of one existing target (e.g. `val y = x` or
   `val y = a.left`). `targets` is a singleton with no condition, and `vd`
   is registered as an *additional name for the same cell*. This is
   **allowed** aliasing.
3. `e` is a conditional mix (e.g. `if (cond) x else Ref(123)`). Each branch
   contributes a conditional target. If the conditions cover all cases
   (`disj` is provably true), `vd` is bound to those existing targets.
   An extra target guarded by `!disj` covers any fresh case.
   The phase records all of these as the alias set of `vd`.

After the body is transformed, `vd` becomes a `Let` if the body never
reassigns it (no `Assignment(vd, _)` was synthesised), or a `LetVar`
otherwise.

### 5.2 Targets could not be computed (`None`)

The fallback relies on the disjointness of the variables that matter to the
binding.

> If the (dealiased) set of mutable free variables of `e` and the set of
> mutable free variables of `b` are *disjoint*, then `b` cannot directly
> modify anything `e` referred to, and the binding is safe.

The check is refined: `e`'s variables are taken only at *terminal* positions
(`terminalVarsOfExprDealiased`) — the locations whose value
actually constitutes the result of `e` — because non-terminal mutations are
handled by the recursive rewrite anyway.

- If the sets are disjoint, the let is allowed. Effects of `b` on `vd` are
  copied back onto `e` (`copyEffects`), preserving observable
  mutations of the underlying cell.
- If they overlap, the rewriter reports the shared variables.

  ```
  Unsupported `val` definition in AntiAliasing
  The following variables of mutable types are shared between the binding
  and the body: ...
  ```

  An example is `IllegalAliasing4.scala` in
  `frontends/benchmarks/verification/invalid/`. A `val b = { if (n > 0) {
  createA(n, alias); B(alias) } else B(A(0)) }` cannot be analysed because
  `alias` (≡ `counter`) appears both as a target of `b` *and* in the body
  outside `b`, and the precise targets of the if-expression cannot be
  reconstructed.

## 6. The aliasing rules of `AntiAliasing`

These rules describe `--old-aliasing`. The benchmarks cited here include
programs whose status changed when the heap approximation became the default.

### 6.1 Aliasing that is allowed

1. **Aliases through value bindings of immutable type.** Anything happens at
   the value level — they are just copies.
2. **`val` aliases of mutable objects, when targets are statically traceable.**
   `val a = x.left` records `a` as an alias of `x.left`. While the path
   still designates the same object, a mutation through `a.foo = ...` must
   update *both* `a` and `x.left` (alias refresh). See `TargetMutation9` in
   `frontends/benchmarks/imperative/valid/`.
3. **Passing a mutable parameter that is then mutated.** The parameter is
   thread-rebound and the caller is rewritten to receive the updated copy.
4. **Multiple `val` aliases sharing *disjoint* paths into the same root.**
   `val lhs = rr.lhs; val rhs = rr.rhs` is fine because the two paths
   `.lhs` and `.rhs` are not prefixes of each other. The targets are
   tracked independently.
5. **Conditional aliases**, as long as the alternatives can be expressed as a
   set of conditional targets — `val y = if (b) a1 else a2` and then
   `y.x = 42` is allowed and is rewritten to two conditional assignments to
   `a1` and `a2`. (Compare `IllegalAliasing3.scala` — same shape with `var`
   is rejected.)
6. **Aliases inside a freshly-constructed object whose components have
   disjoint targets.** `g(a)` where `g` reassigns `a.left.c.x` is fine even
   though the rebuilt `A(...)` for `a` reuses subterms of `a` — see the
   worked examples in `imperative/valid/i1051a.scala` and `i1051b.scala`.

### 6.2 Aliasing that is rejected

The errors below are raised either from `EffectsChecker` (statically, before
the rewrite) or from `AntiAliasing` itself (during rewrite when targets
cannot be computed).

1. **Binding a mutable expression to a `var`.**
   ```
   Cannot bind expression of a mutable type to a `var`
   ```
   The `LetVar` case in `EffectsChecker` rejects `IllegalAliasing3.scala`.
   Rebinding a mutable `var` would require tracking a new target at each
   assignment.

2. **Aliased arguments at a call site.**
   ```
   Illegal passing of aliased parameters
   ```
   `checkAliasing` checks for overlapping targets in calls, ADT/class/tuple
   constructors, array literals, `ArrayUpdated` and `MutableMapUpdated`.
   Targets overlap if either may be a prefix of the other. For example,
   `Trout(c1, c1)` is rejected because the two fields would share `c1`.
   See `ArgumentAliasing.scala`, `IllegalAliasing2.scala` and
   `AliasedFreshExpr.scala`.

3. **Updating a field or array slot of mutable type with a
   non-fresh expression.**
   ```
   Cannot update a field whose type (T) is mutable with a non-fresh
   expression
   ```
   Storing a named mutable object would create a path alias the analyser
   cannot follow. `EffectsChecker` uses `isExpressionFresh` to decide which
   expressions may be stored. See `BadAliasing1.scala`, `BadAliasing2.scala`
   and `BadAliasing3.scala`.

4. **`val v = e` of mutable type where `e`'s and `b`'s mutable variables
   overlap and `e`'s targets cannot be computed.**
   ```
   Illegal aliasing: e
   Hint: this error occurs due to:
     -the type of v (T) being mutable
     -the definition of v not being fresh
     -the definition of v containing variables of mutable types that also
      appear after the declaration of v
   ```
   `EffectsChecker` has this check in its `Let` case. See
   `IllegalAliasing.scala`. The rewriter has a similar check (§5.2).
   ```
   Unsupported `val` definition in AntiAliasing
   ```
   See `IllegalAliasing4.scala`, `MapAliasing1.scala` and `MapAliasing2.scala`.

5. **Capturing a mutable variable in a lambda.**
   ```
   Illegal capturing of variables with mutable type
   ```
   A lambda may only mutate its own (mutable) parameters, never captured
   state. Lambdas with mutable return types must return a fresh value
   (`EffectsChecker`, `Lambda`).

6. **Inner / recursive functions returning non-fresh results.**
   ```
   Illegal recursive functions returning non-fresh result
   ```
   Returning a non-fresh mutable value from a recursive or `LetRec`
   function would let the result alias an argument. `getTargets` follows
   the body of a non-recursive direct callee to track such aliases.

7. **Passing an inner-fun argument that aliases one of its captures.**
   ```
   Illegal passing of aliased local variable
   ```
   An inner function closes over its free mutable vars. Passing one of
   those (or anything aliasing it) as an argument would conflict with the
   capture.

8. **Type-parameter mutability discipline.**
   A type parameter must be declared `@mutable` before it can be
   instantiated with a mutable type. `EffectsChecker` also rejects the
   following types or operations.

   - `Set[T]` and `Bag[T]` with mutable `T`.
   - `Map[K, _]` and `MutableMap[K, _]` with mutable `K`.
   - `MutableMap[_, V]` with mutable `V` for `updated`/`duplicate`.

   These reflect the fact that those collections rely on structural equality
   and copying that mutable types do not support.

9. **Effects in disallowed locations.** `checkEffectsLocations`
   forbids side effects in preconditions, postconditions, termination
   measures, assertions, `forall` predicates, loop invariants, pattern
   guards and `&&`/`||`/`==>` operands. `EffectsChecker` checks the default
   of `Array.fill` for referential transparency and the bodies of `@pure`
   and `@invariant` functions for effects.

10. **Calling a synthetic helper on a class with mutable fields.** Auto-generated
    `equals`/`hashCode`-style methods (`isMutableSynthetic`,
    `EffectsChecker`) can't be analysed and are rejected at call sites.
    ```
    Cannot call '...' on a class with mutable fields
    ```

11. **Ambiguous combined effect on a non-empty path** —
    `Effect.on` rejects a `CombinedKind` effect whose non-empty path would
    collapse to an empty path on the target.

12. **`ArrayUpdated` with effectful sub-expressions.** The array, index
    and new value must be free of effects.

## 7. Why `AntiAliasing` is fragile

- `getTargets` is defined on *pre-transformation* trees only. Any code path
  that would need targets of an expression *after* the rewrite (in particular,
  function applications producing the augmented tuple) must work around
  this. The comment above `mapApplication` describes how a `LetVar` for a
  mutable call result forces target computation to fail when the rewriter
  cannot use the pre-transformation targets.
- The success/failure dichotomy of `mapApplication` means
  the *same* program can be rewritten in two very different shapes depending
  on whether the argument's targets happen to be computable. The lengthy
  comments in `mapApplication` record the worked examples
  (`test1`/`test2`/`t3`/`replaceLhs`) that motivate the two paths.
- The fallback for a `Let` of mutable type (§5) surfaces as `Unsupported
  val definition in AntiAliasing` when its disjointness check fails.
  Changes in the shape of the expression can affect whether targets are
  computable.
- `simplifyOr` and the condition tracking for if-branches feed into target
  equality. Missed simplifications can cascade into spurious "could not
  compute precise targets" errors.
- `normalizer` is doing a lot of work to make the AST
  uniform before the rewrite. Bugs in normalisation manifest as missing
  binders or stale targets later.

## 8. Pointers to the most useful reading

| Question | Where to look |
| -------- | ------------- |
| What is mutable? | `SymbolOps.scala`, `isMutableType` |
| What does the function signature become? | `EffectsAnalyzer.scala`, `getReturnType` |
| What gets evaluated and kept at each program point? | `HeapApproximationGraph.scala`, `build` and `variablesLiveAt` |
| How do heap joins and loops work? | `HeapApproximationAnalysis.scala`, `refineIf`, `refineWhile` and `collapseIterations` |
| What can the heap forget? | `HeapApproximationPoint.scala`, `normalize` and `prune` |
| What makes a call admissible? | `HeapApproximationAnalysis.scala`, `ensureDistinctArguments` and `ensureOpaque` |
| How does a write reach aliases? | `AssignmentRewrite.scala`, `mutationRefreshes` and `writeBackRefreshes` |
| When does the solver check collection indices? | `AssignmentRewrite.scala`, `updateAssertions` and `argumentAssertions` |
| How does `AntiAliasing` compute targets and test freshness? | `EffectsAnalyzer.scala`, `getTargets` and `isExpressionFresh` |
| How does `AntiAliasing` rewrite calls and updates? | `AntiAliasing.scala`, `mapApplication`, `updatedAliasingValDefs` and `updatedTarget` |
| Where are the aliasing regressions? | `frontends/benchmarks/imperative/{valid,invalid}/` for verification outcomes and `frontends/benchmarks/extraction/invalid/` for extraction rejections |
