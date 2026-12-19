/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening
import Stainless.Typing.Functions

/-!
# Typing rules: polymorphic calls

The body of a function is typed in a type environment that binds the type parameters of the
function to the type arguments of the call, read in the type environment of the caller. A value
of a type in one type environment has every type that the type matches in another: the match of
types unfolds the type parameters that each environment binds (`pair_type`), so a type and its
instance match. Matching types are equivalent questions, which the semantics determines alike
(`det_respects`), so a value has the one when it has the other (`hasType_pair`). A call returns
a value of the result type with the type arguments for the type parameters
(`reduces_call_instance`): SystemFR's rule for the application of a type abstraction.

A type parameter of the function matches the type argument that it is bound to (`pair_of_arg`,
`pair_to_arg`), where the type argument is closed (`Closed`): it matches itself pairing no
variables, whatever the environments, and isn't a type parameter.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

variable {O : Oracle} {P : Program}

/-- A value of a type has the types that the type matches, in environments that give equivalent
values to the variables that the match pairs. -/
theorem hasType_pair (hO : O.Sound) (hV : RespectsValues O) {ta tb : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {t u : Ty} (h : GT ta tb v1 v2 t u)
    (ht : HasType O P (.Env ta v1) v t) : HasType O P (.Env tb v2) v u :=
  det_respects hO hV ht (q' := .has_type P (.Env tb v2) v u) ⟨rfl, eqv_refl v, h⟩

/-- A value of a type has the types that the type matches without pairing variables, in all
environments of variables. -/
theorem hasType_pair_closed (hO : O.Sound) (hV : RespectsValues O) {ta tb : List TypeBinding}
    {v1 v2 : List Binding} {v : Value} {t u : Ty} (h : pair_type ta tb [] t u = some [])
    (ht : HasType O P (.Env ta v1) v t) : HasType O P (.Env tb v2) v u :=
  hasType_pair hO hV ⟨[], G.closed h⟩ ht

/-- A type parameter of the callee matches the closed type argument that it is bound to. -/
theorem pair_of_arg {tys tenv : List TypeBinding} {x a : Id} {u : Ty}
    (hl : lookup_type tys x = some (.TypeBinding a u tenv)) (hu : Closed u)
    (hnt : ∀ y, u ≠ .TypeParameter y) :
    pair_type tys tenv [] (.TypeParameter x) u = some [] := by
  rw [pair_type_unfold, if_pos (bound_iff.2 ⟨_, _, _, hl⟩), if_neg (by
    rw [not_bound hnt]; simp), unfold_left_eq, hl]
  dsimp only
  rw [hu tenv tenv []]
  rfl

/-- A closed type argument matches the type parameter of the callee that is bound to it. -/
theorem pair_to_arg {tys tenv : List TypeBinding} {x a : Id} {u : Ty}
    (hl : lookup_type tys x = some (.TypeBinding a u tenv)) (hu : Closed u)
    (hnt : ∀ y, u ≠ .TypeParameter y) :
    pair_type tenv tys [] u (.TypeParameter x) = some [] := by
  rw [pair_type_unfold, not_bound hnt]
  simp only [Bool.false_eq_true, if_false]
  rw [if_pos (bound_iff.2 ⟨_, _, _, hl⟩), unfold_right_eq, hl]
  dsimp only
  rw [hu tenv tenv []]
  rfl

/-- A call whose arguments evaluate returns a value of a type that its result type matches, with
the type parameters of the function bound to the type arguments, when the function's calls
return on these arguments. -/
theorem reduces_call_instance (hO : O.Sound) (hV : RespectsValues O)
    {env : Env} {f : Id} {tparams params : List Id} {T U : Ty} {tps : List Ty}
    {args : List Expr} {vs : List Value} (hargs : EvalsList O P env args vs)
    (h : CallReduces O P f tparams params T tps (env_types env) vs)
    (hT : pair_type (bind_types tparams tps (env_types env)) (env_types env) [] T U = some []) :
    Reduces O P env (.FunctionInvocation f tps args) U := by
  obtain ⟨bs, r, -, hr, ht⟩ := reduces_call hO hargs h
  obtain ⟨tys, vars⟩ := env
  exact ⟨r, hr, hasType_pair_closed hO hV hT ht⟩

/-- Values that have types in the type environment of the caller have the types that they match
in the environment of the body. -/
theorem hasType_of_caller (hO : O.Sound) (hV : RespectsValues O)
    {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding} {vars bs : List Binding}
    {v : Value} {T U : Ty} (hT : pair_type tenv (bind_types tparams tps tenv) [] U T = some [])
    (h : HasType O P (.Env tenv vars) v U) :
    HasType O P (.Env (bind_types tparams tps tenv) bs) v T :=
  hasType_pair_closed hO hV hT h

end Stainless.Typing
