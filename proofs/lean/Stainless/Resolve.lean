/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Resolving types

The oracle resolves the type parameters of a type as the semantics defines it, one equation per
shape of type.
-/

namespace Stainless.Semantics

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
    O.resolve tenv (.ArrayType u) = .ArrayType (O.resolve tenv u) := by rw [hO.resolve]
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

end

end Stainless.Semantics
