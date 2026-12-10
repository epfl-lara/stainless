/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance
import Stainless.Typing.Functions

/-!
# Typing rules: polymorphic calls

The body of a function is typed in a type environment that binds the type parameters of the
function to the type arguments of the call, read in the type environment of the caller. A value
has a type there exactly when it has, in the type environment of the caller, a type that is the
same up to type instantiation (`hasType_instance`). So a call returns a value of the result type
with the type arguments for the type parameters (`reduces_call_instance`): SystemFR's rule for
the application of a type abstraction.

A type parameter of the function is the same as its type argument (`tr_of_arg`, `tr_to_arg`),
where the type argument has no refinement, and the other types are the same when their parts are,
by the rules of `TR`.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Instance

variable {O : Oracle} {P : Program}

/-- A type without refinements is the same as itself in every scope. -/
theorem tr_erased (tys : List TypeBinding) {u : Ty} (he : erase u = u) (S : Scope) :
    TR S tys u tys u := by
  have := tr_erase (tr_refl (ter_refl tys) u (S := Scope.all) fun _ => trivial) S
  rwa [he] at this

/-- A type parameter of the callee is the same as the type argument that it is bound to. -/
theorem tr_of_arg {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding} {x : Id}
    {u : Ty} (hl : lookup_type (bind_types tparams tps tenv) x = some (.TypeBinding x u tenv))
    (he : erase u = u) (S : Scope) :
    TR S (bind_types tparams tps tenv) (.TypeParameter x) tenv u :=
  .unfoldL hl he (tr_erased tenv he _)

/-- A type argument is the same as the type parameter of the callee that is bound to it. -/
theorem tr_to_arg {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding} {x : Id}
    {u : Ty} (hl : lookup_type (bind_types tparams tps tenv) x = some (.TypeBinding x u tenv))
    (he : erase u = u) (S : Scope) :
    TR S tenv u (bind_types tparams tps tenv) (.TypeParameter x) :=
  .unfoldR hl he (tr_erased tenv he _)

/-- A call whose arguments evaluate returns a value of a type that is the same, up to the
instantiation of the type parameters of the function, as the result type, when the function's
calls return on these arguments. -/
theorem reduces_call_instance (hO : O.Sound) (hR : RespectsInstances O) (hP : NoModel P)
    {env : Env} {f : Id} {tparams params : List Id} {T U : Ty} {tps : List Ty}
    {args : List Expr} {vs : List Value} (hargs : EvalsList O P env args vs)
    (h : CallReduces O P f tparams params T tps (env_types env) vs)
    (hT : TR Scope.none (bind_types tparams tps (env_types env)) T (env_types env) U) :
    Reduces O P env (.FunctionInvocation f tps args) U := by
  obtain ⟨bs, r, -, hr, ht⟩ := reduces_call hO hargs h
  obtain ⟨tys, vars⟩ := env
  exact ⟨r, hr, hasType_instance hO hR hP hT (VRT.none _ _) ht⟩

/-- Values that have types in the type environment of the caller have the types that are the
same, up to the instantiation of the type parameters of the function, in the environment of the
body. -/
theorem hasType_of_caller (hO : O.Sound) (hR : RespectsInstances O) (hP : NoModel P)
    {tparams : List Id} {tps : List Ty} {tenv : List TypeBinding} {vars bs : List Binding}
    {v : Value} {T U : Ty} (hT : TR Scope.none tenv U (bind_types tparams tps tenv) T)
    (h : HasType O P (.Env tenv vars) v U) :
    HasType O P (.Env (bind_types tparams tps tenv) bs) v T :=
  hasType_instance hO hR hP hT (VRT.none _ _) h

end Stainless.Typing
