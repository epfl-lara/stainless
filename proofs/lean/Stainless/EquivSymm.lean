/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Equivalent
import Stainless.PairTrans

/-!
# Equivalence of values is symmetric

`eqv_symm` proves that `equiv_value v w = true` implies `equiv_value w v = true`, using match
reversal from `Stainless.PairTrans`.
-/

namespace Stainless.Equivalent

open Stainless.Semantics
open Stainless.PairTrans

theorem lookup_symm {x y : Id} {v1 v2 : List Binding}
    (hv : ∀ v w, lookup_var v1 x = .Ok v → lookup_var v2 y = .Ok w → equiv_value v w = true →
      equiv_value w v = true)
    (h : equiv_lookup x v1 y v2 = true) : equiv_lookup y v2 x v1 = true := by
  rw [lookup_eq] at h ⊢
  revert h hv
  cases lookup_var v1 x <;> cases lookup_var v2 y <;> simp only [lk] <;> intro hv h
  · exact hv _ _ rfl rfl h
  all_goals exact h

theorem captures_symm {ps qs : List IdPair} {v1 v2 : List Binding}
    (hsub : ∀ x y, IdPair.IdPair x y ∈ qs → IdPair.IdPair y x ∈ ps)
    (hv : ∀ x v, lookup_var v1 x = .Ok v → ∀ w, equiv_value v w = true → equiv_value w v = true)
    (h : equiv_captures ps v1 v2 = true) : equiv_captures qs v2 v1 = true := by
  rw [captures_iff] at h ⊢
  intro x y hm
  exact lookup_symm (fun v w hl _ hvw => hv _ _ hl _ hvw) (h y x (hsub x y hm))

theorem values_symm : ∀ (vs ws : List Value), (∀ v ∈ vs, ∀ w, equiv_value v w = true →
    equiv_value w v = true) → equiv_values vs ws = true → equiv_values ws vs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | v :: vs, w :: ws, ih, h => by
    simp only [values_cons, Bool.and_eq_true] at h ⊢
    exact ⟨ih v List.mem_cons_self w h.1,
      values_symm vs ws (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2⟩

theorem bag_symm : ∀ (xs ys : List BagEntry), (∀ v n, BagEntry.BagEntry v n ∈ xs → ∀ w,
    equiv_value v w = true → equiv_value w v = true) → equiv_bag xs ys = true →
    equiv_bag ys xs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | .BagEntry v n :: xs, .BagEntry w m :: ys, ih, h => by
    simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨h.1.1.symm, ih v n List.mem_cons_self w h.1.2⟩,
      bag_symm xs ys (fun a k ha => ih a k (List.mem_cons_of_mem _ ha)) h.2⟩

theorem map_symm : ∀ (xs ys : List MapEntry), (∀ k v, MapEntry.MapEntry k v ∈ xs →
    (∀ w, equiv_value k w = true → equiv_value w k = true) ∧
    (∀ w, equiv_value v w = true → equiv_value w v = true)) → equiv_map xs ys = true →
    equiv_map ys xs = true
  | [], [], _, _ => by simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, ih, h => by
    simp only [map_cons, Bool.and_eq_true] at h ⊢
    have h1 := ih k v List.mem_cons_self
    exact ⟨⟨h1.1 l h.1.1, h1.2 w h.1.2⟩,
      map_symm xs ys (fun a b ha => ih a b (List.mem_cons_of_mem _ ha)) h.2⟩

theorem eqv_symm_k : ∀ (s : Nat) (v w : Value), sizeOf v < s → equiv_value v w = true →
    equiv_value w v = true := by
  intro s
  induction s with
  | zero => intro v w hs; omega
  | succ s ih =>
    intro v w hs h
    rw [eqv_iff] at h ⊢
    cases v
    case ClosureV ps b env =>
      cases env with
      | Env tys vars =>
        simp only [Inv] at h
        obtain ⟨qs, c, tys2, vars2, pairs, rfl, hj, hc⟩ := h
        obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some hj
        obtain ⟨xs', h1', hxsub⟩ := sw_params ps qs []
          (fun _ t _ rho u => (sw_all _ tys tys2 (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _)
            rho u) xs h1
        obtain ⟨ys', h2', hysub⟩ := sw_expr (bind_pairs ps qs []) b c ys h2
        rw [swap_bind] at h2'
        simp only [Inv]
        refine ⟨ps, b, tys, vars, xs' ++ ys', rfl, ?_, ?_⟩
        · simp only [swapAll, List.map_nil] at h1' h2'
          rw [h1', h2']
          simp [join_pairs]
        · refine captures_symm (fun x y hm => ?_) (fun x v hl w hvw => ih v w ?_ hvw) hc
          · rcases List.mem_append.mp hm with hm | hm
            · exact List.mem_append_left _ (hxsub x y hm)
            · exact List.mem_append_right _ (hysub x y hm)
          · have := lookup_size hl
            simp at hs
            omega
    case PropV t env =>
      cases env with
      | Env tys vars =>
        simp only [Inv] at h
        obtain ⟨u, tys2, vars2, pairs, rfl, hj, hc⟩ := h
        obtain ⟨p', hp', hsub⟩ := sw_expr [] t u pairs hj
        simp only [swapAll, List.map_nil] at hp'
        simp only [Inv]
        refine ⟨t, tys, vars, p', rfl, hp', ?_⟩
        refine captures_symm hsub (fun x v hl w hvw => ih v w ?_ hvw) hc
        have := lookup_size hl
        simp at hs
        omega
    case TupleV vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨vs, rfl, values_symm vs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case SetV t xs =>
      simp only [Inv] at h
      obtain ⟨u, ws, rfl, htu, hw⟩ := h
      simp at hs
      exact ⟨t, xs, rfl, htu.symm, values_symm xs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case ADTV c tps vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨vs, rfl, values_symm vs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case ArrayV vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      simp at hs
      exact ⟨vs, rfl, values_symm vs ws (fun v hv w => ih v w
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw⟩
    case BagV t xs =>
      simp only [Inv] at h
      obtain ⟨u, ys, rfl, htu, hy⟩ := h
      simp at hs
      refine ⟨t, xs, rfl, htu.symm, bag_symm xs ys (fun v n hv w => ih v w ?_) hy⟩
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp only [Inv] at h
      obtain ⟨k2, t2, ys, e, rfl, hk, ht, hy, hd⟩ := h
      simp at hs
      refine ⟨k, t, xs, d, rfl, hk.symm, ht.symm, map_symm xs ys (fun a b hv => ?_) hy, ih d e (by omega) hd⟩
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨fun w => ih a w (by omega), fun w => ih b w (by omega)⟩
    all_goals (simp only [Inv] at h; subst h; simp [Inv])

/-- The equivalence of values is symmetric. -/
theorem eqv_symm {v w : Value} (h : equiv_value v w = true) : equiv_value w v = true :=
  eqv_symm_k _ v w (Nat.lt_succ_self _) h

theorem values_symm' {vs ws : List Value} (h : equiv_values vs ws = true) :
    equiv_values ws vs = true :=
  values_symm vs ws (fun _ _ _ => eqv_symm) h

end Stainless.Equivalent
