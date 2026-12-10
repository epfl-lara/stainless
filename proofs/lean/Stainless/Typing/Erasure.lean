/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening

/-!
# Erased types

Erasure is idempotent (`erase_erase`), and an erased type has no expressions, so no variable is
free in it (`notFree_erase`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

theorem erase_all_append_types : ∀ (xs ys : List Ty),
    erase_all (append_types xs ys) = append_types (erase_all xs) (erase_all ys)
  | [], ys => by simp [append_types, erase_all]
  | x :: xs, ys => by simp [append_types, erase_all, erase_all_append_types xs ys]

mutual
/-- Erasure is idempotent. -/
theorem erase_erase : ∀ T : Ty, erase (erase T) = erase T
  | .TupleType ts => by simp [erase, erase_all_erase_all ts]
  | .SetType u => by simp [erase, erase_erase u]
  | .BagType u => by simp [erase, erase_erase u]
  | .MapType u w => by simp [erase, erase_erase u, erase_erase w]
  | .FunctionType ts u => by simp [erase, erase_all_erase_all ts, erase_erase u]
  | .ADTType _ ts => by simp [erase, erase_all_erase_all ts]
  | .RefinementType _ u _ => by simp [erase, erase_erase u]
  | .PiType ps u => by simp [erase, erase_all_erase_params ps, erase_erase u]
  | .SigmaType ps u => by
    simp [erase, erase_all_append_types, erase_all_erase_params ps, erase_all, erase_erase u]
  | .ArrayType u => by simp [erase, erase_erase u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [erase]

theorem erase_all_erase_all : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => by simp [erase_all]
  | t :: ts => by simp [erase_all, erase_erase t, erase_all_erase_all ts]

theorem erase_all_erase_params : ∀ ps : List Param, erase_all (erase_params ps) = erase_params ps
  | [] => by simp [erase_all, erase_params]
  | .Param _ t :: ps => by
    simp [erase_all, erase_params, erase_erase t, erase_all_erase_params ps]
end

/-! ## An erased type has no free variables -/

/-- The type pairs no variables with itself: no expression of it has a free variable. -/
def NoPairs (T : Ty) : Prop := ∀ rho ps, pair_type rho T T = some ps → ps = []

theorem join_nil {a b : Option (List IdPair)} {ps : List IdPair}
    (ha : ∀ xs, a = some xs → xs = []) (hb : ∀ ys, b = some ys → ys = [])
    (h : join_pairs a b = some ps) : ps = [] := by
  cases a with
  | none => simp [join_pairs] at h
  | some xs =>
    cases b with
    | none => simp [join_pairs] at h
    | some ys =>
      simp only [join_pairs, Option.some.injEq] at h
      rw [← h, ha xs rfl, hb ys rfl]; rfl

theorem pairs_if_nil {c : Bool} : ∀ xs, pairs_if c = some xs → xs = [] := by
  intro xs h
  unfold pairs_if at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- Types that pair no variables with themselves pair none as a list. -/
theorem noPairs_list : ∀ {ts : List Ty}, (∀ t ∈ ts, NoPairs t) →
    ∀ rho ps, pair_types rho ts ts = some ps → ps = []
  | [], _, _, _, h => by simp only [pair_types, Option.some.injEq] at h; exact h.symm
  | t :: ts, ht, rho, _, h => by
    simp only [pair_types] at h
    exact join_nil (ht t List.mem_cons_self rho)
      (noPairs_list (fun u hu => ht u (List.mem_cons_of_mem _ hu)) rho) h

theorem append_types_eq : ∀ xs ys : List Ty, append_types xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys => by simp [append_types, append_types_eq xs ys]

mutual
theorem noPairs_erase : ∀ T : Ty, NoPairs (erase T)
  | .TupleType ts => fun rho ps h => by
    simp only [erase, pair_type] at h; exact noPairs_list (noPairsAll_erase_all ts) rho ps h
  | .SetType u => fun rho ps h => by
    simp only [erase, pair_type] at h; exact noPairs_erase u rho ps h
  | .BagType u => fun rho ps h => by
    simp only [erase, pair_type] at h; exact noPairs_erase u rho ps h
  | .ArrayType u => fun rho ps h => by
    simp only [erase, pair_type] at h; exact noPairs_erase u rho ps h
  | .MapType u w => fun rho ps h => by
    simp only [erase, pair_type] at h
    exact join_nil (noPairs_erase u rho) (noPairs_erase w rho) h
  | .FunctionType ts u => fun rho ps h => by
    simp only [erase, pair_type] at h
    exact join_nil (noPairs_list (noPairsAll_erase_all ts) rho) (noPairs_erase u rho) h
  | .ADTType _ ts => fun rho ps h => by
    simp only [erase, pair_type] at h
    exact join_nil pairs_if_nil
      (fun _ h' => join_nil pairs_if_nil (noPairs_list (noPairsAll_erase_all ts) rho) h') h
  | .RefinementType _ u _ => fun rho ps h => by
    simp only [erase] at h; exact noPairs_erase u rho ps h
  | .PiType qs u => fun rho ps h => by
    simp only [erase, pair_type] at h
    exact join_nil (noPairs_list (noPairsAll_erase_params qs) rho) (noPairs_erase u rho) h
  | .SigmaType qs u => fun rho ps h => by
    simp only [erase, pair_type] at h
    refine noPairs_list (fun t ht => ?_) rho ps h
    rw [append_types_eq, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact noPairsAll_erase_params qs t ht
    · exact noPairs_erase u
  | .BVType _ _ | .FPType _ _ => fun rho ps h => by
    simp only [erase, pair_type] at h
    exact join_nil pairs_if_nil pairs_if_nil h
  | .TypeParameter _ => fun rho ps h => by
    simp only [erase, pair_type] at h; exact pairs_if_nil _ h
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .PropType => fun rho ps h => by
    simp only [erase, pair_type, Option.some.injEq] at h; exact h.symm

theorem noPairsAll_erase_all : ∀ ts : List Ty, ∀ t ∈ erase_all ts, NoPairs t
  | [], _, h => by simp [erase_all] at h
  | u :: ts, t, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact noPairs_erase u
    · exact noPairsAll_erase_all ts t h

theorem noPairsAll_erase_params : ∀ qs : List Param, ∀ t ∈ erase_params qs, NoPairs t
  | [], _, h => by simp [erase_params] at h
  | .Param _ u :: qs, t, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact noPairs_erase u
    · exact noPairsAll_erase_params qs t h
end

/-- No variable is free in an erased type. -/
theorem notFree_erase (x : Id) (T : Ty) : NotFree x (erase T) := fun ps h => by
  rw [noPairs_erase T [] ps h]; simp

end Stainless.Typing
