# Stainless XLang

[Plan and proof boundaries](PLAN.md) · [Format](../../docs/XLang.md)

Build from this directory with the pinned Lean toolchain. The library and
command line tool have no external package dependencies.

```sh
lake build
Tests/check.sh
lake env lean Tests/Syntax.lean
lake exe xlang Tests/Sum.xlang
lake exe xlang Tests/Sum.xlang --eval sum 5
lake env lean Tests/Core.lean
lake exe xlang Tests/Sum.xlang /tmp/rewritten.xlang
```

`XLang.read` returns a `Program` carrying a proof that its tree passed the
schema validator. The tree retains all tables and positions. This representation
avoids generating a second set of 295 mutually recursive constructors.
`XLang.read_write` proves exact round-trip equality for every such program,
and `XLang.write_injective` proves injectivity. The writer normalizes whitespace
and discards comments. Quoted tokens retain their spelling and `metadata`
decodes their UTF-16 code units.

`Tools/schema.sh --check` compares the checked-in schema with the compiled
Scala registry using sbt and the JDK. Omit `--check` to regenerate.
`Tests/interop.sh` exports a fresh snapshot, rewrites it twice with Lean and
runs both Stainless evaluators. Set `STAINLESS` to an absolute launcher path
if the repository has no local `stainless-dotty` launcher. The checked-in
fixture has its absolute unit path replaced with a relative one.

The schema checks structure. Treat imports as trusted programs, as with the
Scala reader. In particular no theorem here certifies that a snapshot came
from the Scala frontend.

## The executable core and agreement

`Core.link` selects the requested name (or document-local identifier), traverses
reachable calls, and projects their bodies to a first-order syntax. It supports
BigInt and boolean values, let, negation, arithmetic, JVM division and remainder,
order comparisons, conditionals, recursive calls and contracts. A failed contract
gets stuck. An unknown definition, missing external implementation or unsupported
expression fails linking. The CLI supplies 256 levels of call fuel.

Build the optional agreement library in a Stainless checkout.

```sh
cd agreement
lake build
Tests/check.sh
```

[Agreement.execute_eq](agreement/Agreement/Core.lean) relates successful linking
to the generated `Stainless.Semantics.call` on the embedding of the linked
program for every argument list, fuel and oracle. It includes stuck and exhausted
runs. [Agreement.eval_eq](agreement/Agreement/Core.lean) proves the corresponding
expression lemma by mutual induction with arguments. This proves agreement
after projection. Correctness of Scala extraction, projection from raw syntax,
and later Stainless transformations are separate obligations.

[Agreement/Sum.lean](agreement/Agreement/Sum.lean) proves that the recursive
sum example computes the sum from 1 through n in both evaluators, for every
natural n with n + 1 levels of call fuel. A Lean test checks that the snapshot
projects to that program. The theorem about running a snapshot takes the
projection as a hypothesis.

[Agreement/Arrays.lean](agreement/Agreement/Arrays.lean) defines a representation
relation for first-order values. It proves correspondence of lengths, reads
and writes with the final array semantics. `Runtime.update_correct` also proves
that a successful in-place update is visible at the same address, leaves every
other address unchanged and produces contents related to the functional
`Stainless.Semantics.array_set` result.

The representation relation includes tuples, data constructors, array contents,
sets, bags, maps and scalar closures. The relation on finite collections relates
entries in order. [Agreement.closure_eq](agreement/Agreement/Core.lean) proves
application of a projected scalar closure agrees with Stainless, including
argument shadowing, wrong arities and fuel exhaustion. The relation alone
does not establish agreement for every operation on these collections.

## Extended execution

`lake exe xlang Tests/Sum.xlang --run sum 5` evaluates the raw snapshot with
the experimental interpreter. Supply BigInt arguments in decimal, booleans as
`true` or `false`, and Scala Int arguments as `i32:5`. This evaluator bounds
expression depth, including recursive calls. `Runtime.execute` also returns
the heap. Run `lake env lean Tests/Runtime.lean` to exercise its operations.

The extended evaluator supports lexical closures, tuples, constructor and
literal patterns, guarded matches, finite sets, bags, maps, arrays and basic
fixed-width arithmetic. Structural comparison is limited to immutable keys.
It reports missing operations separately from contract violations.
The agreement theorem above concerns `--eval`. Extensions in `--run` are
tested, with their formal correspondence still to be established.

Mutable locals and array objects use distinct heap locations. The interpreter
checks loop invariants and handles early returns, swaps and snapshots of flat
arrays. It treats read and modification sets as specifications and relies on
Stainless for their verification. Tests include 35 input/output and heap
checks on the existing GenC array benchmark. The interoperability test uses
batched evaluation for that benchmark to avoid repeated JVM class generation
for its IO dependency.

The extended class model handles constructor fields, mutable fields, local
definitions and dispatch in a single-inheritance chain. Overrides are matched
by symbol reference. Patterns can inspect class arguments. Exceptions propagate
through calls and loops. Catch clauses receive program exceptions alone and
finalizers run on return, throw and normal completion. Tests exercise the
Stainless Exceptions1 benchmark.

This is a subset of Scala execution. In particular the model does not implement
trait linearization, custom equality, inherited field initialization, callbacks
to native code, deep mutable snapshots, quantifier solving or choice. It assumes
well-typed inputs and erases type arguments when evaluating bodies.

## Transformation theorems

* [Simplify](XLang/Proofs/Simplify.lean) proves literal folding and identity-let
  elimination preserve every call in mutually recursive programs. The agreement
  module lifts this to Stainless calls via `simplified_call`.
* [Assignments](XLang/Proofs/Assignments.lean) proves a tail block of scalar
  assignments and branches has the same result under in-place binding updates
  and nested immutable lets. It assumes distinct local identifiers and excludes
  aliased locations, escaping closures and loops.
* [Dispatch](XLang/Proofs/Dispatch.lean) proves that a table of direct targets
  constructed from ancestor chains selects the same implementation and capture
  environment as dynamic lookup for a receiver in the table.

These statements concern Lean transformations on the indicated fragments.
They do not prove the full Scala extraction passes.

## GenC

[GenC.arithmetic_eq](XLang/Proofs/GenC.lean) relates the runtime's signed
32-bit operators to a partial model of the corresponding C operators. The C
model assumes 32-bit operations without widening and excludes overflow, zero
divisors and the unrepresentable quotient of the minimum integer by minus one.
This is a theorem about operation semantics, independent of the C printer.

Run `Tests/genc.sh` with a C compiler supporting the undefined behavior
sanitizer. It exports ArrayAlgorithms, passes the snapshot through Lean, runs
GenC on the rewritten snapshot, compiles the emitted C and compares return
values and array contents against the Lean interpreter on 35 runs.
