# Stainless semantics

This file defines what the trees of Stainless's last layer (`stainless.ast`,
the trees that `extraction.pipeline` produces) mean, as an extension of
[Inox's semantics](../inox/proofs/semantics.md). Every Inox expression keeps
its meaning; this file adds the expressions, patterns, values and types that
Stainless has and Inox doesn't.

It is the first layer of a semantics per tree layer, each extending the one
below as the trees do, so that each phase of the extraction can be stated to
preserve meaning. The statement for `InoxEncoder`, the last step into Inox, is
tested by `EncoderSemanticsSuite` (see [README.md](README.md)).

```inox-sem
(import "../inox/proofs/semantics.md")
```

## Failures

A run that violates a contract gets stuck, as a run where an Inox `assume`
doesn't hold does: a precondition, a postcondition or an assertion that
doesn't hold, a match that no case matches, a division by zero, an array index
out of bounds, a `choose` whose predicate the chosen value doesn't satisfy,
and an `error`. Type checking and the VCs rule all of these out. What they
don't rule out is the trusted base: the `assume`s and the contracts of
`@extern` functions, whose bodies are `choose`s of their postconditions. So a
verified program never gets stuck where its trusted assumptions hold.

## Trees

The trees of `stainless.ast.Expressions` and `stainless.ast.Types`, with the
fields that evaluation uses.

- `Ensuring` holds the parameter `res` and body `post` of its postcondition's
  lambda, and `RefinementPattern` those of its predicate.
- Stainless's `Division` and `Remainder` on `BigInt` and on bit-vectors are
  the JVM's: on `BigInt`, they round toward zero, while Inox's are euclidean,
  and on bit-vectors, they fail on a zero divisor, where Inox's are defined.
  The trees are the same in Stainless and in Inox, so `JVMDivision` and
  `JVMRemainder` stand for them: the translation from Stainless's trees picks
  them by the type of the operands.
- An `UnapplyPattern` holds the `isEmpty` and `get` accessors of its `unapply`
  function, with their type arguments, which Stainless finds from the
  function's flags and types.
- A `LargeArray` holds its elements in order of their indices.
- `Annotated` and `Decreases` keep only what evaluation uses: the body.
- `NoTree` stands for an expression that has no meaning, `Choose` for a value
  that a model gives (see below), and `SizedADT` is a constructor applied to
  its arguments, with a size that only termination checking uses.

`RecursiveType`, `ValueType` and `AnnotatedType` are types for the type
checker: a value has them when it has the type they wrap, an ADT type for
`RecursiveType`. The translation into the semantics replaces them with it.

```inox-sem
(extend-datatype Expr
  (NoTree)
  (Choose (res Id) (tps (List Type)) (args (List Expr)) (tpe Type) (pred Expr))
  (Require (pred Expr) (body Expr))
  (Annotated (body Expr))
  (Ensuring (body Expr) (res Id) (post Expr))
  (Assert (pred Expr) (body Expr))
  (MatchExpr (scrutinee Expr) (cases (List MatchCase)))
  (Passes (in Expr) (out Expr) (cases (List MatchCase)))
  (JVMDivision (lhs Expr) (rhs Expr))
  (JVMRemainder (lhs Expr) (rhs Expr))
  (JVMShiftLeft (lhs Expr) (rhs Expr))
  (JVMAShiftRight (lhs Expr) (rhs Expr))
  (JVMLShiftRight (lhs Expr) (rhs Expr))
  (FiniteArray (elems (List Expr)))
  (LargeArray (elems (List ArrayEntry)) (default Expr) (size Expr))
  (ArraySelect (array Expr) (index Expr))
  (ArrayUpdated (array Expr) (index Expr) (value Expr))
  (ArrayLength (array Expr))
  (Decreases (body Expr))
  (Max (exprs (List Expr)))
  (SizedADT (id Id) (tps (List Type)) (args (List Expr)) (size Expr)))

(datatype ArrayEntry
  (ArrayEntry (index Int) (value Expr)))

(datatype MatchCase
  (MatchCase (pattern Pattern) (guard (Option Expr)) (rhs Expr)))

(datatype Pattern
  (WildcardPattern (binder (Option Id)))
  (ADTPattern (binder (Option Id)) (id Id) (subs (List Pattern)))
  (TuplePattern (binder (Option Id)) (subs (List Pattern)))
  (LiteralPattern (binder (Option Id)) (lit Expr))
  (AlternativePattern (binder (Option Id)) (subs (List Pattern)))
  (RefinementPattern (underlying Pattern) (param Id) (pred Expr))
  (UnapplyPattern (binder (Option Id)) (recs (List Expr)) (id Id) (tps (List Type))
    (is-empty Id) (is-empty-tps (List Type)) (get Id) (get-tps (List Type)) (subs (List Pattern))))

(extend-datatype Type
  (ArrayType (base Type)))

(extend-datatype Value
  (ArrayV (elems (List Value))))
```

## Contracts

A precondition gets stuck when it doesn't hold, whoever calls the function: the
statement about a program assumes that the entry point's own precondition
holds, and every other call is checked. A postcondition is checked on the
value of the body, and an assertion before its body. `Annotated` and
`Decreases` mean their bodies: the measure of `Decreases` is checked by
termination, not by evaluation.

```inox-sem
(case eval (Require pred body)
  (let! ((b (eval-bool P guarded fuel env pred)))
    (if b (eval P guarded fuel env body) (Stuck))))

(case eval (Ensuring body res post)
  (let! ((v (eval P guarded fuel env body))
         (b (eval-bool P guarded fuel (env-bind env res v) post)))
    (if b (Ok v) (Stuck))))

(case eval (Assert pred body)
  (let! ((b (eval-bool P guarded fuel env pred)))
    (if b (eval P guarded fuel env body) (Stuck))))

(case eval (Annotated body)
  (eval P guarded fuel env body))

(case eval (Decreases body)
  (eval P guarded fuel env body))

(case eval (NoTree)
  (Stuck))
```

## Choices

A `choose` is a value that a model gives, as it gives the uninterpreted
functions: the model has an interpretation named by the `choose`'s `res`, at
the types `tps` that the value depends on, and the `choose` applies it to its
`args`, the variables that the value depends on. Its body is evaluated with
its parameters bound to their values, as the body of an uninterpreted function
is, with a step of fuel. The value must satisfy the `choose`'s predicate,
which the model is chosen to ensure wherever a value does; otherwise the run
gets stuck. That the value has the `choose`'s type is not checked by the
evaluation, which asks no question of types: it is assumed of the model, as
the types of the results of its uninterpreted functions are.

The type and value arguments of a `choose` are those of the uninterpreted
function that `InoxEncoder` makes of it: those of its function when it is a
function's body, and otherwise the type parameters and variables that its type
refers to.

```inox-sem
(case eval (Choose res tps args tpe pred)
  (let! ((vs (eval-list P guarded fuel env args)))
    (if (<= fuel 0)
      (OutOfFuel)
      (match P
        ((Program _ _ _ is _ _)
          (let! ((i (lookup-interpretation is res (erase-all (resolve-all (env-types env) tps)))))
            (match i
              ((Interpretation _ _ params _ _ body)
                (let! ((bs (bind-all params vs))
                       (v (eval P guarded (- fuel 1) (Env (Nil) bs) body))
                       (b (eval-bool P guarded fuel (env-bind env res v) pred)))
                  (if b (Ok v) (Stuck)))))))))))
```

## Pattern matching

The cases are tried in order. A case applies when its pattern matches the
scrutinee and its guard, evaluated with the pattern's bindings, holds. A match
that no case applies to gets stuck. Matching a pattern evaluates the
expressions it holds, and gives the bindings of its binders, or `None` if the
value doesn't match.

- An alternative pattern matches when one of its alternatives does, and binds
  only its own binder, as Scala's alternatives have none.
- A refinement pattern matches when its underlying pattern does and its
  predicate holds for the value, with the underlying pattern's bindings.
- An unapply pattern calls its `unapply` function on its receivers and the
  value, and doesn't match when `isEmpty` holds of the result. Otherwise its
  subpatterns match the result of `get`: the whole result for one subpattern,
  and its elements, a tuple, for several.

`Passes` holds when `out` is the result of matching `in` against its cases,
with `out` itself when none applies.

```inox-sem
(case eval (MatchExpr scrutinee cases)
  (let! ((v (eval P guarded fuel env scrutinee)))
    (eval-cases P guarded fuel env v cases (Stuck))))

(case eval (Passes in out cases)
  (let! ((o (eval P guarded fuel env out))
         (v (eval P guarded fuel env in))
         (r (eval-cases P guarded fuel env v cases (Ok o)))
         (same (value-eq P fuel o r)))
    (Ok (BoolV same))))

(define (eval-cases (P Program) (guarded Bool) (fuel Int) (env Env) (v Value) (cases (List MatchCase)) (none (Result Value))) (Result Value)
  (match cases
    ((Nil) none)
    ((Cons (MatchCase pat guard rhs) rest)
      (let! ((m (match-pattern P guarded fuel env v pat)))
        (match m
          ((None) (eval-cases P guarded fuel env v rest none))
          ((Some bs)
            (match env
              ((Env tys vars)
                (let ((inner (Env tys (append-env bs vars))))
                  (match guard
                    ((None) (eval P guarded fuel inner rhs))
                    ((Some g)
                      (let! ((b (eval-bool P guarded fuel inner g)))
                        (if b (eval P guarded fuel inner rhs) (eval-cases P guarded fuel env v rest none))))))))))))))

(define (bind-binder (b (Option Id)) (v Value) (bs (List Binding))) (List Binding)
  (match b
    ((None) bs)
    ((Some x) (Cons (Binding x v) bs))))

(define (add-binder (b (Option Id)) (v Value) (m (Option (List Binding)))) (Option (List Binding))
  (match m
    ((None) (None))
    ((Some bs) (Some (bind-binder b v bs)))))

(define (match-pattern (P Program) (guarded Bool) (fuel Int) (env Env) (v Value) (p Pattern)) (Result (Option (List Binding)))
  (match p
    ((WildcardPattern b) (Ok (Some (bind-binder b v (Nil)))))
    ((ADTPattern b c subs)
      (match v
        ((ADTV d _ vs)
          (if (= c d)
            (let! ((m (match-patterns P guarded fuel env vs subs)))
              (Ok (add-binder b v m)))
            (Ok (None))))
        (_ (Stuck))))
    ((TuplePattern b subs)
      (match v
        ((TupleV vs)
          (let! ((m (match-patterns P guarded fuel env vs subs)))
            (Ok (add-binder b v m))))
        (_ (Stuck))))
    ((LiteralPattern b lit)
      (let! ((l (eval P guarded fuel env lit))
             (same (value-eq P fuel v l)))
        (if same (Ok (Some (bind-binder b v (Nil)))) (Ok (None)))))
    ((AlternativePattern b subs)
      (let! ((any (match-any P guarded fuel env v subs)))
        (if any (Ok (Some (bind-binder b v (Nil)))) (Ok (None)))))
    ((RefinementPattern under x pred)
      (let! ((m (match-pattern P guarded fuel env v under)))
        (match m
          ((None) (Ok (None)))
          ((Some bs)
            (let! ((b (eval-bool P guarded fuel (env-bind env x v) pred)))
              (if b (Ok (Some bs)) (Ok (None))))))))
    ((UnapplyPattern b recs f tps is-empty is-empty-tps get get-tps subs)
      (let! ((rs (eval-list P guarded fuel env recs))
             (u (call P guarded fuel f tps (env-types env) (append-values rs (Cons v (Nil)))))
             (e (call P guarded fuel is-empty is-empty-tps (env-types env) (Cons u (Nil)))))
        (match e
          ((BoolV true) (Ok (None)))
          ((BoolV false)
            (let! ((g (call P guarded fuel get get-tps (env-types env) (Cons u (Nil))))
                   (m (match-patterns P guarded fuel env (unapplied g (patterns-length subs)) subs)))
              (Ok (add-binder b v m))))
          (_ (Stuck)))))))

;; the values that the subpatterns of an extractor match: the result of `get`
;; for one, and the elements of the tuple it is for several
(define (unapplied (g Value) (n Int)) (List Value)
  (if (= n 1)
    (Cons g (Nil))
    (match g
      ((TupleV vs) vs)
      (_ (Nil)))))

(define (patterns-length (ps (List Pattern))) Int
  (match ps
    ((Nil) 0)
    ((Cons _ rest) (+ 1 (patterns-length rest)))))

(define (match-any (P Program) (guarded Bool) (fuel Int) (env Env) (v Value) (ps (List Pattern))) (Result Bool)
  (match ps
    ((Nil) (Ok false))
    ((Cons p rest)
      (let! ((m (match-pattern P guarded fuel env v p)))
        (match m
          ((None) (match-any P guarded fuel env v rest))
          ((Some _) (Ok true)))))))

(define (match-patterns (P Program) (guarded Bool) (fuel Int) (env Env) (vs (List Value)) (ps (List Pattern))) (Result (Option (List Binding)))
  (match ps
    ((Nil)
      (match vs
        ((Nil) (Ok (Some (Nil))))
        (_ (Stuck))))
    ((Cons p rest)
      (match vs
        ((Nil) (Stuck))
        ((Cons v others)
          (let! ((m (match-pattern P guarded fuel env v p)))
            (match m
              ((None) (Ok (None)))
              ((Some bs)
                (let! ((n (match-patterns P guarded fuel env others rest)))
                  (match n
                    ((None) (Ok (None)))
                    ((Some cs) (Ok (Some (append-env bs cs))))))))))))))

(define (append-values (xs (List Value)) (ys (List Value))) (List Value)
  (match xs
    ((Nil) ys)
    ((Cons x rest) (Cons x (append-values rest ys)))))
```

## Integer division

On the JVM, `BigInt`'s `/` rounds toward zero and `%` has the sign of the
dividend. Both get stuck on a zero divisor, on `BigInt`s and on bit-vectors,
which otherwise divide as Inox's do.

```inox-sem
(case eval (JVMDivision lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (if (zero-divisor b)
      (Stuck)
      (match a
        ((IntV x)
          (match b
            ((IntV y) (Ok (IntV (tdiv x y))))
            (_ (Stuck))))
        (_ (arith-div a b))))))

(case eval (JVMRemainder lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (if (zero-divisor b)
      (Stuck)
      (match a
        ((IntV x)
          (match b
            ((IntV y) (Ok (IntV (trem x y))))
            (_ (Stuck))))
        (_ (arith-rem a b))))))

(define (zero-divisor (b Value)) Bool
  (match b
    ((IntV y) (= y 0))
    ((BVV _ _ y) (= y 0))
    (_ false)))
```

## Shifts

The JVM's shifts on `Int`s and `Long`s take the amount modulo the width, so
`1 << 33` is `2`. Inox's, from SMT-LIB, shift everything out instead. Both
agree on amounts from `0` to the width.

```inox-sem
(define (jvm-shift (op BitOp) (a Value) (b Value)) (Result Value)
  (match a
    ((BVV s w x)
      (match b
        ((BVV t v y) (if (same-bv s w t v) (Ok (bit-op op s w x (mod y w))) (Stuck)))
        (_ (Stuck))))
    (_ (Stuck))))

(case eval (JVMShiftLeft lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (jvm-shift (ShiftLeftOp) a b)))

(case eval (JVMAShiftRight lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (jvm-shift (AShiftRightOp) a b)))

(case eval (JVMLShiftRight lhs rhs)
  (let! ((a (eval P guarded fuel env lhs)) (b (eval P guarded fuel env rhs)))
    (jvm-shift (LShiftRightOp) a b)))
```

## Arrays

An array is a value that holds its elements, indexed from `0` by `Int`s. At
this layer, arrays are values: updating one gives a new array. Reading or
updating out of bounds gets stuck, as does a negative size. Two arrays are
equal when their elements are, comparing an array with a value of another kind
gets stuck, as Inox's equality does, and a value of `(ArrayType base)` is an
array of fewer than `2^31` values of `base`.

```inox-sem
(case eval (FiniteArray elems)
  (let! ((vs (eval-list P guarded fuel env elems)))
    (Ok (ArrayV vs))))

(case eval (LargeArray elems default size)
  (let! ((es (eval-entries P guarded fuel env elems))
         (d (eval P guarded fuel env default))
         (n (eval-index P guarded fuel env size)))
    (if (< n 0) (Stuck) (Ok (ArrayV (array-fill 0 n d es))))))

(case eval (ArraySelect array index)
  (let! ((vs (eval-array P guarded fuel env array))
         (i (eval-index P guarded fuel env index)))
    (array-get vs i)))

(case eval (ArrayUpdated array index value)
  (let! ((vs (eval-array P guarded fuel env array))
         (i (eval-index P guarded fuel env index))
         (v (eval P guarded fuel env value))
         (ws (array-set vs i v)))
    (Ok (ArrayV ws))))

(case eval (ArrayLength array)
  (let! ((vs (eval-array P guarded fuel env array)))
    (Ok (bv true 32 (values-length vs)))))

(define (eval-array (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result (List Value))
  (let! ((a (eval P guarded fuel env e)))
    (match a
      ((ArrayV vs) (Ok vs))
      (_ (Stuck)))))

(define (eval-index (P Program) (guarded Bool) (fuel Int) (env Env) (e Expr)) (Result Int)
  (let! ((a (eval P guarded fuel env e)))
    (match a
      ((BVV s w x) (Ok (bv-int s w x)))
      (_ (Stuck)))))

(datatype ArrayEntryValue
  (ArrayEntryValue (index Int) (value Value)))

(define (eval-entries (P Program) (guarded Bool) (fuel Int) (env Env) (es (List ArrayEntry))) (Result (List ArrayEntryValue))
  (match es
    ((Nil) (Ok (Nil)))
    ((Cons (ArrayEntry i e) rest)
      (let! ((v (eval P guarded fuel env e))
             (vs (eval-entries P guarded fuel env rest)))
        (Ok (Cons (ArrayEntryValue i v) vs))))))

(define (entry-at (es (List ArrayEntryValue)) (i Int) (d Value)) Value
  (match es
    ((Nil) d)
    ((Cons (ArrayEntryValue j v) rest) (if (= i j) v (entry-at rest i d)))))

(define (array-fill (i Int) (n Int) (d Value) (es (List ArrayEntryValue))) (List Value)
  (if (<= n i)
    (Nil)
    (Cons (entry-at es i d) (array-fill (+ i 1) n d es))))

(define (array-get (vs (List Value)) (i Int)) (Result Value)
  (match vs
    ((Nil) (Stuck))
    ((Cons v rest) (if (= i 0) (Ok v) (array-get rest (- i 1))))))

(define (array-set (vs (List Value)) (i Int) (v Value)) (Result (List Value))
  (match vs
    ((Nil) (Stuck))
    ((Cons w rest)
      (if (= i 0)
        (Ok (Cons v rest))
        (let! ((ws (array-set rest (- i 1) v)))
          (Ok (Cons w ws)))))))

(define (values-length (vs (List Value))) Int
  (match vs
    ((Nil) 0)
    ((Cons _ rest) (+ 1 (values-length rest)))))

(case value-eq (ArrayV xs)
  (match b
    ((ArrayV ys) (values-eq P fuel xs ys))
    (_ (Stuck))))

(case has-type (ArrayType base)
  (match v
    ((ArrayV vs) (and (all-have-type P env vs base) (< (values-length vs) (pow2 31))))
    (_ false)))

(case erase (ArrayType base) (ArrayType (erase base)))
(case resolve (ArrayType base) (ArrayType (resolve tenv base)))
(case subst-type (ArrayType base) (ArrayType (subst-type s base)))

(case declared-type (ArrayType base) (declared-type ss base))
```

## Other expressions

`Max` is the largest of its integers. A `SizedADT` is the constructor
applied to its arguments, as `ADT`, after evaluating its size.

```inox-sem
(case eval (Max exprs)
  (let! ((vs (eval-list P guarded fuel env exprs)))
    (int-max vs)))

(define (int-max (vs (List Value))) (Result Value)
  (match vs
    ((Cons (IntV x) (Nil)) (Ok (IntV x)))
    ((Cons (IntV x) rest)
      (let! ((m (int-max rest)))
        (match m
          ((IntV y) (Ok (IntV (if (< x y) y x))))
          (_ (Stuck)))))
    (_ (Stuck))))

(case eval (SizedADT c tps args size)
  (let! ((vs (eval-list P guarded fuel env args))
         (n (eval P guarded fuel env size)))
    (construct P guarded fuel env c tps vs)))
```

## Free variables

A variable occurs free in a Stainless expression as in Inox's (see "Captured
environments" in Inox's semantics): outside its binders. The `res` of a
`choose` and of an `Ensuring` is bound in its predicate. The binders of a
pattern are bound in the guard and the right-hand side of its case, and the
parameter of a refinement pattern in its predicate only; the expressions and
types that a pattern holds are evaluated outside its binders.

```inox-sem
(case occurs-free (NoTree) false)

(case occurs-free (Choose res1 tps1 args1 tpe1 pred1)
  (or (occurs-free-types x tps1)
    (or (occurs-free-exprs x args1)
      (or (occurs-free-type x tpe1) (and (not (= x res1)) (occurs-free x pred1))))))

(case occurs-free (Require pred1 body1)
  (or (occurs-free x pred1) (occurs-free x body1)))

(case occurs-free (Annotated body1)
  (occurs-free x body1))

(case occurs-free (Ensuring body1 res1 post1)
  (or (occurs-free x body1) (and (not (= x res1)) (occurs-free x post1))))

(case occurs-free (Assert pred1 body1)
  (or (occurs-free x pred1) (occurs-free x body1)))

(case occurs-free (MatchExpr scrutinee1 cases1)
  (or (occurs-free x scrutinee1) (occurs-free-cases x cases1)))

(case occurs-free (Passes in1 out1 cases1)
  (or (occurs-free x in1) (or (occurs-free x out1) (occurs-free-cases x cases1))))

(case occurs-free (JVMDivision lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (JVMRemainder lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (JVMShiftLeft lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (JVMAShiftRight lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (JVMLShiftRight lhs1 rhs1)
  (or (occurs-free x lhs1) (occurs-free x rhs1)))

(case occurs-free (FiniteArray elems1)
  (occurs-free-exprs x elems1))

(case occurs-free (LargeArray elems1 default1 size1)
  (or (occurs-free-array-entries x elems1) (or (occurs-free x default1) (occurs-free x size1))))

(case occurs-free (ArraySelect array1 index1)
  (or (occurs-free x array1) (occurs-free x index1)))

(case occurs-free (ArrayUpdated array1 index1 value1)
  (or (occurs-free x array1) (or (occurs-free x index1) (occurs-free x value1))))

(case occurs-free (ArrayLength array1)
  (occurs-free x array1))

(case occurs-free (Decreases body1)
  (occurs-free x body1))

(case occurs-free (Max exprs1)
  (occurs-free-exprs x exprs1))

(case occurs-free (SizedADT id1 tps1 args1 size1)
  (or (occurs-free-types x tps1) (or (occurs-free-exprs x args1) (occurs-free x size1))))

(case occurs-free-type (ArrayType base1)
  (occurs-free-type x base1))

(define (occurs-free-array-entries (x Id) (es (List ArrayEntry))) Bool
  (match es
    ((Nil) false)
    ((Cons (ArrayEntry _ v) rest) (or (occurs-free x v) (occurs-free-array-entries x rest)))))

(define (occurs-free-cases (x Id) (cs (List MatchCase))) Bool
  (match cs
    ((Nil) false)
    ((Cons (MatchCase p g r) rest)
      (or (occurs-free-pattern x p)
        (or (and (not (mem-id x (pattern-ids p (Nil))))
              (or (occurs-free-guard x g) (occurs-free x r)))
          (occurs-free-cases x rest))))))

(define (occurs-free-guard (x Id) (g (Option Expr))) Bool
  (match g
    ((None) false)
    ((Some e) (occurs-free x e))))

;; the variables that matching a pattern binds, added to `acc`
(define (pattern-ids (p Pattern) (acc (List Id))) (List Id)
  (match p
    ((WildcardPattern b) (binder-ids b acc))
    ((ADTPattern b _ subs) (binder-ids b (patterns-ids subs acc)))
    ((TuplePattern b subs) (binder-ids b (patterns-ids subs acc)))
    ((LiteralPattern b _) (binder-ids b acc))
    ((AlternativePattern b _) (binder-ids b acc))
    ((RefinementPattern under _ _) (pattern-ids under acc))
    ((UnapplyPattern b _ _ _ _ _ _ _ subs) (binder-ids b (patterns-ids subs acc)))))

(define (patterns-ids (ps (List Pattern)) (acc (List Id))) (List Id)
  (match ps
    ((Nil) acc)
    ((Cons p rest) (pattern-ids p (patterns-ids rest acc)))))

(define (binder-ids (b (Option Id)) (acc (List Id))) (List Id)
  (match b
    ((None) acc)
    ((Some y) (Cons y acc))))

;; whether `x` occurs free in the expressions and types that a pattern holds
(define (occurs-free-pattern (x Id) (p Pattern)) Bool
  (match p
    ((WildcardPattern _) false)
    ((ADTPattern _ _ subs) (occurs-free-patterns x subs))
    ((TuplePattern _ subs) (occurs-free-patterns x subs))
    ((LiteralPattern _ lit) (occurs-free x lit))
    ((AlternativePattern _ subs) (occurs-free-patterns x subs))
    ((RefinementPattern under y pred)
      (or (occurs-free-pattern x under) (and (not (= x y)) (occurs-free x pred))))
    ((UnapplyPattern _ recs _ tps _ is-empty-tps _ get-tps subs)
      (or (occurs-free-exprs x recs)
        (or (occurs-free-types x tps)
          (or (occurs-free-types x is-empty-tps)
            (or (occurs-free-types x get-tps) (occurs-free-patterns x subs))))))))

(define (occurs-free-patterns (x Id) (ps (List Pattern))) Bool
  (match ps
    ((Nil) false)
    ((Cons p rest) (or (occurs-free-pattern x p) (occurs-free-patterns x rest)))))
```

## Equivalent values

Inox defines when two expressions match, up to the names of their bound
variables, and the pairs of free variables that matching them gives (see
"Equivalent values" in Inox's semantics). Stainless's expressions match in the
same way. The binders of a pattern are bound in its guard and its right-hand
side in the order in which matching binds them: a pattern's own binder first,
then those of its subpatterns, in order. The parameter of a refinement pattern
is bound in its predicate only.

A `choose` matches a `choose` of the same interpretation whose arguments,
type and predicate match, its `res` being bound in its predicate. Its value
must have its type in its environment, so the oracle must answer alike on
equivalent values at matching types in environments that give equivalent
values to the variables that the types pair: those of two equivalent
closures with a parameter of each type.

Two arrays are equivalent when their elements are.

```inox-sem
(case equiv-value (ArrayV xs) (match w ((ArrayV ys) (equiv-values xs ys)) (_ false)))

(case pair-expr (NoTree)
  (match f ((NoTree) (Some (Nil))) (_ (None))))

(case pair-expr (Choose res1 tps1 args1 tpe1 pred1)
  (match f
    ((Choose res2 tps2 args2 tpe2 pred2)
      (join-pairs (pairs-if (= res1 res2))
        (join-pairs (pair-types tys1 tys2 rho tps1 tps2)
          (join-pairs (pair-exprs tys1 tys2 rho args1 args2)
            (join-pairs (pair-type tys1 tys2 rho tpe1 tpe2) (pair-expr tys1 tys2 (Cons (IdPair res1 res2) rho) pred1 pred2))))))
    (_ (None))))

(case pair-expr (Require pred1 body1)
  (match f ((Require pred2 body2) (join-pairs (pair-expr tys1 tys2 rho pred1 pred2) (pair-expr tys1 tys2 rho body1 body2))) (_ (None))))

(case pair-expr (Annotated body1)
  (match f ((Annotated body2) (pair-expr tys1 tys2 rho body1 body2)) (_ (None))))

(case pair-expr (Ensuring body1 res1 post1)
  (match f ((Ensuring body2 res2 post2) (join-pairs (pair-expr tys1 tys2 rho body1 body2) (pair-expr tys1 tys2 (Cons (IdPair res1 res2) rho) post1 post2))) (_ (None))))

(case pair-expr (Assert pred1 body1)
  (match f ((Assert pred2 body2) (join-pairs (pair-expr tys1 tys2 rho pred1 pred2) (pair-expr tys1 tys2 rho body1 body2))) (_ (None))))

(case pair-expr (MatchExpr scrutinee1 cases1)
  (match f ((MatchExpr scrutinee2 cases2) (join-pairs (pair-expr tys1 tys2 rho scrutinee1 scrutinee2) (pair-cases tys1 tys2 rho cases1 cases2))) (_ (None))))

(case pair-expr (Passes in1 out1 cases1)
  (match f ((Passes in2 out2 cases2) (join-pairs (pair-expr tys1 tys2 rho in1 in2) (join-pairs (pair-expr tys1 tys2 rho out1 out2) (pair-cases tys1 tys2 rho cases1 cases2)))) (_ (None))))

(case pair-expr (JVMDivision lhs1 rhs1)
  (match f ((JVMDivision lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (JVMRemainder lhs1 rhs1)
  (match f ((JVMRemainder lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (JVMShiftLeft lhs1 rhs1)
  (match f ((JVMShiftLeft lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (JVMAShiftRight lhs1 rhs1)
  (match f ((JVMAShiftRight lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (JVMLShiftRight lhs1 rhs1)
  (match f ((JVMLShiftRight lhs2 rhs2) (join-pairs (pair-expr tys1 tys2 rho lhs1 lhs2) (pair-expr tys1 tys2 rho rhs1 rhs2))) (_ (None))))

(case pair-expr (FiniteArray elems1)
  (match f ((FiniteArray elems2) (pair-exprs tys1 tys2 rho elems1 elems2)) (_ (None))))

(case pair-expr (LargeArray elems1 default1 size1)
  (match f ((LargeArray elems2 default2 size2) (join-pairs (pair-array-entries tys1 tys2 rho elems1 elems2) (join-pairs (pair-expr tys1 tys2 rho default1 default2) (pair-expr tys1 tys2 rho size1 size2)))) (_ (None))))

(case pair-expr (ArraySelect array1 index1)
  (match f ((ArraySelect array2 index2) (join-pairs (pair-expr tys1 tys2 rho array1 array2) (pair-expr tys1 tys2 rho index1 index2))) (_ (None))))

(case pair-expr (ArrayUpdated array1 index1 value1)
  (match f ((ArrayUpdated array2 index2 value2) (join-pairs (pair-expr tys1 tys2 rho array1 array2) (join-pairs (pair-expr tys1 tys2 rho index1 index2) (pair-expr tys1 tys2 rho value1 value2)))) (_ (None))))

(case pair-expr (ArrayLength array1)
  (match f ((ArrayLength array2) (pair-expr tys1 tys2 rho array1 array2)) (_ (None))))

(case pair-expr (Decreases body1)
  (match f ((Decreases body2) (pair-expr tys1 tys2 rho body1 body2)) (_ (None))))

(case pair-expr (Max exprs1)
  (match f ((Max exprs2) (pair-exprs tys1 tys2 rho exprs1 exprs2)) (_ (None))))

(case pair-expr (SizedADT id1 tps1 args1 size1)
  (match f ((SizedADT id2 tps2 args2 size2) (join-pairs (pairs-if (= id1 id2)) (join-pairs (pair-types tys1 tys2 rho tps1 tps2) (join-pairs (pair-exprs tys1 tys2 rho args1 args2) (pair-expr tys1 tys2 rho size1 size2))))) (_ (None))))

(case pair-shape (ArrayType base1)
  (match u ((ArrayType base2) (pair-type tys1 tys2 rho base1 base2)) (_ (None))))

(define (pair-array-entries (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (es (List ArrayEntry)) (fs (List ArrayEntry))) (Option (List IdPair))
  (match es
    ((Nil) (match fs ((Nil) (Some (Nil))) (_ (None))))
    ((Cons (ArrayEntry i e) es2)
      (match fs
        ((Cons (ArrayEntry j g) fs2)
          (join-pairs (pairs-if (= i j)) (join-pairs (pair-expr tys1 tys2 rho e g) (pair-array-entries tys1 tys2 rho es2 fs2))))
        (_ (None))))))

(define (pair-binder (b (Option Id)) (c (Option Id)) (rho (List IdPair))) (List IdPair)
  (match b
    ((Some x) (match c ((Some y) (Cons (IdPair x y) rho)) (_ rho)))
    (_ rho)))

;; the pairs of the binders of two patterns, in the order in which matching binds
;; them, before `rho`
(define (binder-pairs (p Pattern) (q Pattern) (rho (List IdPair))) (List IdPair)
  (match p
    ((WildcardPattern b) (match q ((WildcardPattern c) (pair-binder b c rho)) (_ rho)))
    ((ADTPattern b _ subs)
      (match q ((ADTPattern c _ subs2) (pair-binder b c (binders-pairs subs subs2 rho))) (_ rho)))
    ((TuplePattern b subs)
      (match q ((TuplePattern c subs2) (pair-binder b c (binders-pairs subs subs2 rho))) (_ rho)))
    ((LiteralPattern b _) (match q ((LiteralPattern c _) (pair-binder b c rho)) (_ rho)))
    ((AlternativePattern b _) (match q ((AlternativePattern c _) (pair-binder b c rho)) (_ rho)))
    ((RefinementPattern under _ _)
      (match q ((RefinementPattern under2 _ _) (binder-pairs under under2 rho)) (_ rho)))
    ((UnapplyPattern b _ _ _ _ _ _ _ subs)
      (match q ((UnapplyPattern c _ _ _ _ _ _ _ subs2) (pair-binder b c (binders-pairs subs subs2 rho))) (_ rho)))))

(define (binders-pairs (ps (List Pattern)) (qs (List Pattern)) (rho (List IdPair))) (List IdPair)
  (match ps
    ((Cons p ps2)
      (match qs ((Cons q qs2) (binder-pairs p q (binders-pairs ps2 qs2 rho))) (_ rho)))
    (_ rho)))

(define (same-binder (b (Option Id)) (c (Option Id))) Bool
  (match b
    ((None) (match c ((None) true) (_ false)))
    ((Some _) (match c ((Some _) true) (_ false)))))

;; the pairs of the free variables of the expressions in two patterns
(define (pair-pattern (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (p Pattern) (q Pattern)) (Option (List IdPair))
  (match p
    ((WildcardPattern b) (match q ((WildcardPattern c) (pairs-if (same-binder b c))) (_ (None))))
    ((ADTPattern b id1 subs1)
      (match q
        ((ADTPattern c id2 subs2)
          (join-pairs (pairs-if (and (same-binder b c) (= id1 id2))) (pair-patterns tys1 tys2 rho subs1 subs2)))
        (_ (None))))
    ((TuplePattern b subs1)
      (match q
        ((TuplePattern c subs2) (join-pairs (pairs-if (same-binder b c)) (pair-patterns tys1 tys2 rho subs1 subs2)))
        (_ (None))))
    ((LiteralPattern b lit1)
      (match q
        ((LiteralPattern c lit2) (join-pairs (pairs-if (same-binder b c)) (pair-expr tys1 tys2 rho lit1 lit2)))
        (_ (None))))
    ((AlternativePattern b subs1)
      (match q
        ((AlternativePattern c subs2) (join-pairs (pairs-if (same-binder b c)) (pair-patterns tys1 tys2 rho subs1 subs2)))
        (_ (None))))
    ((RefinementPattern under1 x1 pred1)
      (match q
        ((RefinementPattern under2 x2 pred2)
          (join-pairs (pair-pattern tys1 tys2 rho under1 under2) (pair-expr tys1 tys2 (Cons (IdPair x1 x2) rho) pred1 pred2)))
        (_ (None))))
    ((UnapplyPattern b recs1 id1 tps1 ie1 iet1 get1 gett1 subs1)
      (match q
        ((UnapplyPattern c recs2 id2 tps2 ie2 iet2 get2 gett2 subs2)
          (join-pairs
            (pairs-if (and (same-binder b c) (and (= id1 id2) (and (= ie1 ie2) (= get1 get2)))))
            (join-pairs (pair-types tys1 tys2 rho tps1 tps2)
              (join-pairs (pair-types tys1 tys2 rho iet1 iet2)
                (join-pairs (pair-types tys1 tys2 rho gett1 gett2)
                  (join-pairs (pair-exprs tys1 tys2 rho recs1 recs2) (pair-patterns tys1 tys2 rho subs1 subs2)))))))
        (_ (None))))))

(define (pair-patterns (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (ps (List Pattern)) (qs (List Pattern))) (Option (List IdPair))
  (match ps
    ((Nil) (match qs ((Nil) (Some (Nil))) (_ (None))))
    ((Cons p ps2)
      (match qs
        ((Cons q qs2) (join-pairs (pair-pattern tys1 tys2 rho p q) (pair-patterns tys1 tys2 rho ps2 qs2)))
        (_ (None))))))

(define (pair-guard (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (g (Option Expr)) (h (Option Expr))) (Option (List IdPair))
  (match g
    ((None) (match h ((None) (Some (Nil))) (_ (None))))
    ((Some e) (match h ((Some f) (pair-expr tys1 tys2 rho e f)) (_ (None))))))

(define (pair-cases (tys1 (List TypeBinding)) (tys2 (List TypeBinding)) (rho (List IdPair)) (cs (List MatchCase)) (ds (List MatchCase))) (Option (List IdPair))
  (match cs
    ((Nil) (match ds ((Nil) (Some (Nil))) (_ (None))))
    ((Cons (MatchCase p g r) cs2)
      (match ds
        ((Cons (MatchCase q h s) ds2)
          (let ((inner (binder-pairs p q rho)))
            (join-pairs (pair-pattern tys1 tys2 rho p q)
              (join-pairs (pair-guard tys1 tys2 inner g h)
                (join-pairs (pair-expr tys1 tys2 inner r s) (pair-cases tys1 tys2 rho cs2 ds2))))))
        (_ (None))))))

(define (respects-has-type (P Program) (env Env) (x Id) (v Value) (tpe Type)
    (env2 Env) (y Id) (w Value) (tpe2 Type)) Bool
  (or (not (and (equiv-value v w)
        (equiv-value (ClosureV (Cons (Param x tpe) (Nil)) (UnitLiteral) env)
          (ClosureV (Cons (Param y tpe2) (Nil)) (UnitLiteral) env2))))
    (= (has-type P env v tpe) (has-type P env2 w tpe2))))
(case pure-expr (NoTree) true)
(case pure-expr (Choose _ tps args tpe pred)
  (and (and (declared-types ss tps) (pure-exprs ss args)) (and (declared-type ss tpe) (pure-expr ss pred))))
(case pure-expr (Require pred body) (and (pure-expr ss pred) (pure-expr ss body)))
(case pure-expr (Annotated body) (pure-expr ss body))
(case pure-expr (Ensuring body _ post) (and (pure-expr ss body) (pure-expr ss post)))
(case pure-expr (Assert pred body) (and (pure-expr ss pred) (pure-expr ss body)))
(case pure-expr (MatchExpr scrutinee cases) (and (pure-expr ss scrutinee) (pure-cases ss cases)))
(case pure-expr (Passes in out cases) (and (and (pure-expr ss in) (pure-expr ss out)) (pure-cases ss cases)))
(case pure-expr (JVMDivision lhs rhs) (and (pure-expr ss lhs) (pure-expr ss rhs)))
(case pure-expr (JVMRemainder lhs rhs) (and (pure-expr ss lhs) (pure-expr ss rhs)))
(case pure-expr (JVMShiftLeft lhs rhs) (and (pure-expr ss lhs) (pure-expr ss rhs)))
(case pure-expr (JVMAShiftRight lhs rhs) (and (pure-expr ss lhs) (pure-expr ss rhs)))
(case pure-expr (JVMLShiftRight lhs rhs) (and (pure-expr ss lhs) (pure-expr ss rhs)))
(case pure-expr (FiniteArray elems) (pure-exprs ss elems))
(case pure-expr (LargeArray elems default size)
  (and (pure-array-entries ss elems) (and (pure-expr ss default) (pure-expr ss size))))
(case pure-expr (ArraySelect array index) (and (pure-expr ss array) (pure-expr ss index)))
(case pure-expr (ArrayUpdated array index value)
  (and (and (pure-expr ss array) (pure-expr ss index)) (pure-expr ss value)))
(case pure-expr (ArrayLength array) (pure-expr ss array))
(case pure-expr (Decreases body) (pure-expr ss body))
(case pure-expr (Max exprs) (pure-exprs ss exprs))
(case pure-expr (SizedADT _ tps args size)
  (and (declared-types ss tps) (and (pure-exprs ss args) (pure-expr ss size))))

(define (pure-array-entries (ss (List Sort)) (es (List ArrayEntry))) Bool
  (match es
    ((Nil) true)
    ((Cons (ArrayEntry _ e) rest) (and (pure-expr ss e) (pure-array-entries ss rest)))))

(define (pure-guard (ss (List Sort)) (g (Option Expr))) Bool
  (match g
    ((None) true)
    ((Some e) (pure-expr ss e))))

(define (pure-pattern (ss (List Sort)) (p Pattern)) Bool
  (match p
    ((WildcardPattern _) true)
    ((ADTPattern _ _ subs) (pure-patterns ss subs))
    ((TuplePattern _ subs) (pure-patterns ss subs))
    ((LiteralPattern _ lit) (pure-expr ss lit))
    ((AlternativePattern _ subs) (pure-patterns ss subs))
    ((RefinementPattern under _ pred) (and (pure-pattern ss under) (pure-expr ss pred)))
    ((UnapplyPattern _ recs _ tps _ iet _ gett subs)
      (and (and (pure-exprs ss recs) (declared-types ss tps))
        (and (and (declared-types ss iet) (declared-types ss gett)) (pure-patterns ss subs))))))

(define (pure-patterns (ss (List Sort)) (ps (List Pattern))) Bool
  (match ps
    ((Nil) true)
    ((Cons p rest) (and (pure-pattern ss p) (pure-patterns ss rest)))))

(define (pure-cases (ss (List Sort)) (cs (List MatchCase))) Bool
  (match cs
    ((Nil) true)
    ((Cons (MatchCase p g r) rest)
      (and (and (pure-pattern ss p) (pure-guard ss g)) (and (pure-expr ss r) (pure-cases ss rest))))))
```
