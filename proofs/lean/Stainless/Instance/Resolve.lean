/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Values

/-!
# The same up to type instantiation: resolved types

Two types that are the same up to type instantiation resolve to types that erase to the same
type (`tr_resolve`). Two lists of type arguments that are so bind the type parameters of a
definition in type environments that bind the same type parameters to such types (`ter_bind`).
-/

namespace Stainless.Instance
open Stainless.Semantics

section
variable {O : Oracle} (hO : O.Sound)
include hO

theorem resolve_param (tenv : List TypeBinding) (x : Id) :
    O.resolve tenv (.TypeParameter x) = match lookup_type tenv x with
      | some (.TypeBinding _ u uenv) => O.resolve uenv u
      | none => .TypeParameter x := by
  rw [hO.resolve]
  rfl

theorem resolve_tuple (tenv : List TypeBinding) (ts : List Ty) :
    O.resolve tenv (.TupleType ts) = .TupleType (O.resolve_all tenv ts) := by rw [hO.resolve]
theorem resolve_set (tenv : List TypeBinding) (u : Ty) :
    O.resolve tenv (.SetType u) = .SetType (O.resolve tenv u) := by rw [hO.resolve]
theorem resolve_bag (tenv : List TypeBinding) (u : Ty) :
    O.resolve tenv (.BagType u) = .BagType (O.resolve tenv u) := by rw [hO.resolve]
theorem resolve_map (tenv : List TypeBinding) (u w : Ty) :
    O.resolve tenv (.MapType u w) = .MapType (O.resolve tenv u) (O.resolve tenv w) := by
  rw [hO.resolve]
theorem resolve_function (tenv : List TypeBinding) (ts : List Ty) (u : Ty) :
    O.resolve tenv (.FunctionType ts u) =
      .FunctionType (O.resolve_all tenv ts) (O.resolve tenv u) := by rw [hO.resolve]
theorem resolve_adt (tenv : List TypeBinding) (s : Id) (ts : List Ty) :
    O.resolve tenv (.ADTType s ts) = .ADTType s (O.resolve_all tenv ts) := by rw [hO.resolve]
theorem resolve_refinement (tenv : List TypeBinding) (x : Id) (u : Ty) (p : Expr) :
    O.resolve tenv (.RefinementType x u p) = .RefinementType x (O.resolve tenv u) p := by
  rw [hO.resolve]
theorem resolve_pi (tenv : List TypeBinding) (ps : List Param) (u : Ty) :
    O.resolve tenv (.PiType ps u) = .PiType (O.resolve_params tenv ps) (O.resolve tenv u) := by
  rw [hO.resolve]
theorem resolve_sigma (tenv : List TypeBinding) (ps : List Param) (u : Ty) :
    O.resolve tenv (.SigmaType ps u) =
      .SigmaType (O.resolve_params tenv ps) (O.resolve tenv u) := by rw [hO.resolve]
theorem resolve_array (tenv : List TypeBinding) (u : Ty) :
    O.resolve tenv (.ArrayType u) = .ArrayType u := by rw [hO.resolve]
theorem resolve_nil (tenv : List TypeBinding) : O.resolve_all tenv [] = [] := by
  rw [hO.resolve_all]
theorem resolve_cons (tenv : List TypeBinding) (t : Ty) (ts : List Ty) :
    O.resolve_all tenv (t :: ts) = O.resolve tenv t :: O.resolve_all tenv ts := by
  rw [hO.resolve_all]
theorem resolve_params_nil (tenv : List TypeBinding) : O.resolve_params tenv [] = [] := by
  rw [hO.resolve_params]
theorem resolve_params_cons (tenv : List TypeBinding) (x : Id) (t : Ty) (ps : List Param) :
    O.resolve_params tenv (.Param x t :: ps) =
      .Param x (O.resolve tenv t) :: O.resolve_params tenv ps := by
  rw [hO.resolve_params]

mutual
/-- Types that are the same up to type instantiation resolve to types with the same erasure. -/
theorem tr_resolve : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {t u : Ty},
    TR S tys₁ t tys₂ u → erase (O.resolve tys₁ t) = erase (O.resolve tys₂ u)
  | _, _, _, _, _, .free h1 h2 => by rw [resolve_param hO, resolve_param hO, h1, h2]
  | _, _, _, _, _, .param h1 h2 h3 => by
    rw [resolve_param hO, resolve_param hO, h1, h2]; exact tr_resolve h3
  | _, _, _, _, _, .unfoldL h1 _ h3 => by rw [resolve_param hO, h1]; exact tr_resolve h3
  | _, _, _, _, _, .unfoldR h1 _ h3 => by rw [resolve_param hO, h1]; exact tr_resolve h3
  | _, _, _, _, _, .integerType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .booleanType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .unitType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .charType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .realType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .stringType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .bVType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .fPType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .roundingModeType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .propType_ => by rw [hO.resolve, hO.resolve]
  | _, _, _, _, _, .tupleType_ h => by
    rw [resolve_tuple hO, resolve_tuple hO, erase, erase, trs_resolve h]
  | _, _, _, _, _, .setType_ h => by rw [resolve_set hO, resolve_set hO, erase, erase, tr_resolve h]
  | _, _, _, _, _, .bagType_ h => by rw [resolve_bag hO, resolve_bag hO, erase, erase, tr_resolve h]
  | _, _, _, _, _, .mapType_ h1 h2 => by
    rw [resolve_map hO, resolve_map hO, erase, erase, tr_resolve h1, tr_resolve h2]
  | _, _, _, _, _, .functionType_ h1 h2 => by
    rw [resolve_function hO, resolve_function hO, erase, erase, trs_resolve h1, tr_resolve h2]
  | _, _, _, _, _, .aDTType_ h => by
    rw [resolve_adt hO, resolve_adt hO, erase, erase, trs_resolve h]
  | _, _, _, _, _, .refinementType_ h _ => by
    rw [resolve_refinement hO, resolve_refinement hO, erase, erase, tr_resolve h]
  | _, _, _, _, _, .piType_ h1 h2 => by
    rw [resolve_pi hO, resolve_pi hO, erase, erase, prs_resolve h1, tr_resolve h2]
  | _, _, _, _, _, .sigmaType_ h1 h2 => by
    rw [resolve_sigma hO, resolve_sigma hO, erase, erase, prs_resolve h1, tr_resolve h2]
  | _, _, _, _, _, .arrayType_ _ => by rw [resolve_array hO, resolve_array hO]
theorem trs_resolve : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ts us : List Ty},
    TRs S tys₁ ts tys₂ us → erase_all (O.resolve_all tys₁ ts) = erase_all (O.resolve_all tys₂ us)
  | _, _, _, _, _, .nil => by rw [resolve_nil hO, resolve_nil hO]
  | _, _, _, _, _, .cons h1 h2 => by
    rw [resolve_cons hO, resolve_cons hO, erase_all, erase_all, tr_resolve h1, trs_resolve h2]
theorem prs_resolve : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ps qs : List Param},
    PRs S tys₁ ps tys₂ qs →
      erase_params (O.resolve_params tys₁ ps) = erase_params (O.resolve_params tys₂ qs)
  | _, _, _, _, _, .nil => by rw [resolve_params_nil hO, resolve_params_nil hO]
  | _, _, _, _, _, .cons h1 h2 => by
    rw [resolve_params_cons hO, resolve_params_cons hO, erase_params, erase_params,
      tr_resolve h1, prs_resolve h2]
end

end

theorem PRs.ids : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ps qs : List Param},
    PRs S tys₁ ps tys₂ qs → param_ids ps = param_ids qs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ h => by simp only [param_ids]; rw [h.ids]

theorem TRs.length : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ts us : List Ty},
    TRs S tys₁ ts tys₂ us → ts.length = us.length
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ h => by simp [h.length]

/-- Type arguments that are the same up to type instantiation bind the type parameters of a
definition in related type environments. -/
theorem ter_bind : ∀ (tparams : List Id) {tys₁ tys₂ : List TypeBinding} {ts us : List Ty},
    TRs Scope.all tys₁ ts tys₂ us → TER (bind_types tparams ts tys₁) (bind_types tparams us tys₂)
  | [], _, _, _, _, _ => fun x => by simp [bind_types, lookup_type]
  | _ :: _, _, _, _, _, .nil => fun x => by simp [bind_types, lookup_type]
  | y :: tparams, _, _, _, _, .cons h1 h2 => fun x => by
    simp only [bind_types, lookup_type]
    by_cases hx : x = y
    · simp only [hx, dite_true]; exact h1
    · simp only [hx, dite_false]; exact ter_bind tparams h2 x

end Stainless.Instance
