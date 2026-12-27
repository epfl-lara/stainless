/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.EquivSymm

/-!
# Equivalence of values is transitive

`eqv_trans` proves that `equiv_value u v = true` and `equiv_value v w = true` imply
`equiv_value u w = true`, using the composition of matches from `Stainless.PairTrans`.
-/

namespace Stainless.Equivalent

open Stainless.Semantics
open Stainless.PairTrans

/-- Whatever is equivalent to a value that `u` is equivalent to is equivalent to `u`. -/
def TransAt (u : Value) : Prop :=
  ∀ v w, equiv_value u v = true → equiv_value v w = true → equiv_value u w = true

theorem captures_trans {o1 o2 o3 : Option (List IdPair)} {ps qs : List IdPair}
    {v1 v2 v3 : List Binding} (ht : Tr o1 o2 o3) (h1 : o1 = some ps) (h2 : o2 = some qs)
    (hv : ∀ x v, lookup_var v1 x = .Ok v → TransAt v)
    (e1 : equiv_captures ps v1 v2 = true) (e2 : equiv_captures qs v2 v3 = true) :
    ∃ rs, o3 = some rs ∧ equiv_captures rs v1 v3 = true := by
  obtain ⟨rs, h3, hm⟩ := ht _ _ h1 h2
  refine ⟨rs, h3, ?_⟩
  rw [captures_iff] at e1 e2 ⊢
  intro x z hxz
  obtain ⟨y, hxy, hyz⟩ := hm x z hxz
  have a := e1 x y hxy
  have b := e2 y z hyz
  rw [lookup_eq] at a b ⊢
  revert a b
  cases hl : lookup_var v1 x <;> cases lookup_var v2 y <;> cases lookup_var v3 z <;>
    simp only [lk, Bool.false_eq_true, false_implies, implies_true, imp_self]
  exact hv _ _ hl _ _

theorem values_trans : ∀ (us vs ws : List Value), (∀ u ∈ us, TransAt u) →
    equiv_values us vs = true → equiv_values vs ws = true → equiv_values us ws = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | u :: us, v :: vs, w :: ws, ih, h, h' => by
    simp only [values_cons, Bool.and_eq_true] at h h' ⊢
    exact ⟨ih u (.head _) v w h.1 h'.1,
      values_trans us vs ws (fun a ha => ih a (.tail _ ha)) h.2 h'.2⟩

theorem bag_trans : ∀ (xs ys zs : List BagEntry),
    (∀ v n, BagEntry.BagEntry v n ∈ xs → TransAt v) →
    equiv_bag xs ys = true → equiv_bag ys zs = true → equiv_bag xs zs = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | .BagEntry u n :: xs, .BagEntry v m :: ys, .BagEntry w k :: zs, ih, h, h' => by
    simp only [bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h h' ⊢
    exact ⟨⟨h.1.1.trans h'.1.1, ih u n (.head _) v w h.1.2 h'.1.2⟩,
      bag_trans xs ys zs (fun a k ha => ih a k (.tail _ ha)) h.2 h'.2⟩

theorem map_trans : ∀ (xs ys zs : List MapEntry),
    (∀ k v, MapEntry.MapEntry k v ∈ xs → TransAt k ∧ TransAt v) →
    equiv_map xs ys = true → equiv_map ys zs = true → equiv_map xs zs = true
  | [], [], _, _, _, h => h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, h => by simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: ys, .MapEntry m x :: zs, ih, h, h' => by
    simp only [map_cons, Bool.and_eq_true] at h h' ⊢
    have h1 := ih k v (.head _)
    exact ⟨⟨h1.1 l m h.1.1 h'.1.1, h1.2 w x h.1.2 h'.1.2⟩,
      map_trans xs ys zs (fun a b ha => ih a b (.tail _ ha)) h.2 h'.2⟩

theorem eqv_trans_k : ∀ (s : Nat) (u : Value), sizeOf u < s → TransAt u := by
  intro s
  induction s with
  | zero => intro u hs; omega
  | succ s ih =>
    intro u hs v w h h'
    rw [eqv_iff] at h ⊢
    cases u
    case ClosureV ps b env =>
      obtain ⟨tys, vars⟩ := env
      simp only [Inv] at h
      obtain ⟨qs, c, tys2, vars2, pairs, rfl, hj, hc⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨ws, d, tys3, vars3, pairs', rfl, hj', hc'⟩ := h'
      have t := Tr.join_params (tr_params ps qs ws .nil fun _ t _ r1 r2 r3 u w hc =>
          (tr_all _ tys tys2 tys3 (Nat.lt_succ_self _) _).2 t (Nat.lt_succ_self _) r1 r2 r3 u w hc)
        fun h1 h2 => tr_expr (A := tys) (B := tys2) (C := tys3)
          (comp_bind ps qs ws h1 h2 .nil) b c d
      obtain ⟨rs, e1, e2⟩ := captures_trans t hj hj' (fun x v hl => ih v (by
        have := lookup_size hl
        simp at hs
        omega)) hc hc'
      exact ⟨ws, d, tys3, vars3, rs, rfl, e1, e2⟩
    case PropV t env =>
      obtain ⟨tys, vars⟩ := env
      simp only [Inv] at h
      obtain ⟨u, tys2, vars2, pairs, rfl, hj, hc⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨x, tys3, vars3, pairs', rfl, hj', hc'⟩ := h'
      obtain ⟨rs, e1, e2⟩ := captures_trans (tr_expr .nil t u x) hj hj' (fun x v hl => ih v (by
        have := lookup_size hl
        simp at hs
        omega)) hc hc'
      exact ⟨x, tys3, vars3, rs, rfl, e1, e2⟩
    case TupleV vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨xs, rfl, hx⟩ := h'
      simp at hs
      exact ⟨xs, rfl, values_trans vs ws xs (fun v hv => ih v
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw hx⟩
    case SetV t xs =>
      simp only [Inv] at h
      obtain ⟨u, ws, rfl, htu, hw⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨x, ys, rfl, hux, hy⟩ := h'
      simp at hs
      exact ⟨x, ys, rfl, htu.trans hux, values_trans xs ws ys (fun v hv => ih v
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw hy⟩
    case ADTV c tps vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨xs, rfl, hx⟩ := h'
      simp at hs
      exact ⟨xs, rfl, values_trans vs ws xs (fun v hv => ih v
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw hx⟩
    case ArrayV vs =>
      simp only [Inv] at h
      obtain ⟨ws, rfl, hw⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨xs, rfl, hx⟩ := h'
      simp at hs
      exact ⟨xs, rfl, values_trans vs ws xs (fun v hv => ih v
        (by have := List.sizeOf_lt_of_mem hv; omega)) hw hx⟩
    case BagV t xs =>
      simp only [Inv] at h
      obtain ⟨u, ws, rfl, htu, hw⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨x, ys, rfl, hux, hy⟩ := h'
      simp at hs
      refine ⟨x, ys, rfl, htu.trans hux, bag_trans xs ws ys (fun v n hv => ih v ?_) hw hy⟩
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp only [Inv] at h
      obtain ⟨k2, t2, ys, e, rfl, hk, ht, hy, hd⟩ := h
      rw [eqv_iff] at h'
      simp only [Inv] at h' ⊢
      obtain ⟨k3, t3, zs, f, rfl, hk', ht', hz, he⟩ := h'
      simp at hs
      refine ⟨k3, t3, zs, f, rfl, hk.trans hk', ht.trans ht', map_trans xs ys zs (fun a b hv => ?_)
        hy hz, ih d (by omega) e f hd he⟩
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨ih a (by omega), ih b (by omega)⟩
    all_goals (simp only [Inv] at h; subst h; exact (eqv_iff _ _).1 h')

/-- The equivalence of values is transitive. -/
theorem eqv_trans {u v w : Value} (h : equiv_value u v = true) (h' : equiv_value v w = true) :
    equiv_value u w = true :=
  eqv_trans_k _ u (Nat.lt_succ_self _) v w h h'

end Stainless.Equivalent
