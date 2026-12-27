/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types
import Stainless.Respects.Functions

/-!
# Congruence respects equivalence

`same_upto_with` and `congruent` give equal answers on equivalent values under answers that
respect `SQ`.
-/

namespace Stainless.Equivalent
open Stainless.Semantics
open Classical

section
variable {O : Oracle} {qa : Question → Bool}

theorem qe_eq (hqa : Respecting SQ qa) {q q' : Question} (h : QE q q') : qa q = qa q' :=
  hqa q q' (.inr (.step h))

theorem append_entries_ev : ∀ {xs xs' ys ys' : List MapEntry}, EM xs xs' → EM ys ys' →
    EM (append_entries xs ys) (append_entries xs' ys')
  | [], [], _, _, _, hy => by simpa [append_entries] using hy
  | [], _ :: _, _, _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry _ _ :: _, [], _, _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry k v :: xs, .MapEntry l w :: xs', _, _, h, hy => by
    change equiv_map _ _ = true at h
    simp only [map_cons, Bool.and_eq_true] at h
    show equiv_map _ _ = true
    simp only [append_entries, map_cons, Bool.and_eq_true]
    exact ⟨h.1, append_entries_ev h.2 hy⟩

theorem distinct_keys_ev (hV : RespectsValues O) {P : Program} {n : Int} :
    ∀ {es es' : List MapEntry} {acc acc' : List Value}, EVs acc acc' → EM es es' →
      distinct_keys O P n acc es = distinct_keys O P n acc' es'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry _ _ :: _, [], _, _, _, h => by change equiv_map _ _ = true at h; simp at h
  | .MapEntry k v :: es, .MapEntry l w :: es', acc, acc', ha, h => by
    change equiv_map _ _ = true at h
    simp only [map_cons, Bool.and_eq_true] at h
    have ha' : EVs (k :: acc) (l :: acc') := by
      show equiv_values _ _ = true
      simp only [values_cons, Bool.and_eq_true]; exact ⟨h.1.1, ha⟩
    have hs := hV.set_contains P n acc k acc' l
    simp only [respects_set_contains, ha, h.1.1, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at hs
    simp only [distinct_keys, hs, distinct_keys_ev hV ha h.2, distinct_keys_ev hV ha' h.2]

theorem keys_cover_ev (hV : RespectsValues O) {P : Program} {n : Int} {t t' : Ty}
    (ht : erase t = erase t') {xs xs' ys ys' : List MapEntry} (hx : EM xs xs') (hy : EM ys ys') :
    keys_cover O P n t xs ys = keys_cover O P n t' xs' ys' := by
  simp only [keys_cover, ht,
    distinct_keys_ev hV (acc := []) (acc' := []) (by simp [EVs]) (append_entries_ev hx hy)]

theorem value_holds_ev (hqa : Respecting SQ qa) {P : Program} {v w : Value} (h : EV v w) :
    value_holds_with O qa P v = value_holds_with O qa P w := by
  apply eqv_elim _ _ h <;> intros <;> (try rfl)
  case prop t ta vars u tb vars2 pairs hp hc =>
    exact qe_eq hqa ⟨rfl, ge_of_prop hp hc⟩

theorem value_fails_ev (hqa : Respecting SQ qa) {P : Program} {v w : Value} (h : EV v w) :
    value_fails_with O qa P v = value_fails_with O qa P w := by
  apply eqv_elim _ _ h <;> intros <;> (try rfl)
  case prop t ta vars u tb vars2 pairs hp hc =>
    exact qe_eq hqa ⟨rfl, ge_of_prop hp hc⟩

/-- Sameness at depth `n` gives equal answers on equivalent values whose sizes add up to less
than `N`. -/
def SameBelow (P : Program) (n : Int) (N : Nat) : Prop :=
  ∀ u u' w w', sizeOf u + sizeOf w < N → EV u u' → EV w w' →
    same_upto_with O qa P n u w = same_upto_with O qa P n u' w'

/-- The sizes of lists and entries, for `omega`. -/
macro "size_omega" : tactic => `(tactic| (
  simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec,
    MapEntry.MapEntry.sizeOf_spec, Value.TupleV.sizeOf_spec, Value.SetV.sizeOf_spec,
    Value.BagV.sizeOf_spec, Value.MapV.sizeOf_spec, Value.ADTV.sizeOf_spec,
    Value.ArrayV.sizeOf_spec] at *
  omega))

theorem all_same_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N) :
    ∀ (xs xs' ys ys' : List Value), EVs xs xs' → EVs ys ys' → sizeOf xs + sizeOf ys < N →
      all_same_upto_with O qa P n xs ys = all_same_upto_with O qa P n xs' ys'
  | [], [], [], [], _, _, _ => rfl
  | [], [], _ :: _, _ :: _, _, _, _ => by simp only [all_same_upto_with]
  | _ :: _, _ :: _, [], [], _, _, _ => by simp only [all_same_upto_with]
  | x :: xs, x' :: xs', y :: ys, y' :: ys', hx, hy, hN => by
    change equiv_values _ _ = true at hx hy
    simp only [values_cons, Bool.and_eq_true] at hx hy
    simp only [all_same_upto_with]
    rw [hs x x' y y' (by size_omega) hx.1 hy.1, all_same_eq hs xs xs' ys ys' hx.2 hy.2 (by size_omega)]
  | [], _ :: _, _, _, hx, _, _ => by change equiv_values _ _ = true at hx; simp at hx
  | _ :: _, [], _, _, hx, _, _ => by change equiv_values _ _ = true at hx; simp at hx
  | _, _, [], _ :: _, _, hy, _ => by change equiv_values _ _ = true at hy; simp at hy
  | _, _, _ :: _, [], _, hy, _ => by change equiv_values _ _ = true at hy; simp at hy

theorem same_member_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {a b : Value} (hab : EV a b) :
    ∀ (xs ys : List Value), EVs xs ys → sizeOf xs + sizeOf a < N →
      same_member_with O qa P n xs a = same_member_with O qa P n ys b
  | [], [], _, _ => by simp only [same_member_with]
  | [], _ :: _, h, _ => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, y :: ys, h, hN => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [same_member_with]
    rw [hs a b x y (by size_omega) hab h.1, same_member_eq hs hab xs ys h.2 (by size_omega)]

theorem same_subset_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {ys ys' : List Value} (hy : EVs ys ys') :
    ∀ (xs xs' : List Value), EVs xs xs' → sizeOf xs + sizeOf ys < N →
      same_subset_with O qa P n xs ys = same_subset_with O qa P n xs' ys'
  | [], [], _, _ => by simp only [same_subset_with]
  | [], _ :: _, h, _ => by change equiv_values _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_values _ _ = true at h; simp at h
  | x :: xs, x' :: xs', h, hN => by
    change equiv_values _ _ = true at h
    simp only [values_cons, Bool.and_eq_true] at h
    simp only [same_subset_with]
    rw [same_member_eq hs h.1 ys ys' hy (by size_omega), same_subset_eq hs hy xs xs' h.2 (by size_omega)]

theorem same_count_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {v v' : Value} (hv : EV v v') :
    ∀ (ys ys' : List BagEntry), EB ys ys' → sizeOf ys + sizeOf v < N →
      same_count_with O qa P n ys v = same_count_with O qa P n ys' v'
  | [], [], _, _ => by simp only [same_count_with]
  | [], _ :: _, h, _ => by change equiv_bag _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_bag _ _ = true at h; simp at h
  | ⟨y, k⟩ :: ys, ⟨y', m⟩ :: ys', h, hN => by
    change equiv_bag _ _ = true at h
    simp only [equiv_bag, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hy⟩, hr⟩ := h
    simp only [same_count_with, hs v v' y y' (by size_omega) hv hy,
      same_count_eq hs hv ys ys' hr (by size_omega)]

theorem same_element_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {x x' : Value} (hx : EV x x') :
    ∀ (ys ys' : List BagEntry), EB ys ys' → sizeOf ys + sizeOf x < N →
      same_element_with O qa P n ys x = same_element_with O qa P n ys' x'
  | [], [], _, _ => by simp only [same_element_with]
  | [], _ :: _, h, _ => by change equiv_bag _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_bag _ _ = true at h; simp at h
  | ⟨y, k⟩ :: ys, ⟨y', m⟩ :: ys', h, hN => by
    change equiv_bag _ _ = true at h
    simp only [equiv_bag, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hy⟩, hr⟩ := h
    simp only [same_element_with, hs x x' y y' (by size_omega) hx hy,
      same_element_eq hs hx ys ys' hr (by size_omega)]

theorem same_counts_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {ys ys' : List BagEntry} (hy : EB ys ys') :
    ∀ (seen seen' xs xs' : List BagEntry), EB seen seen' → EB xs xs' →
      sizeOf seen + sizeOf xs + sizeOf ys < N →
      same_counts_with O qa P n seen xs ys = same_counts_with O qa P n seen' xs' ys'
  | _, _, [], [], _, _, _ => by simp only [same_counts_with]
  | _, _, [], _ :: _, _, h, _ => by change equiv_bag _ _ = true at h; simp at h
  | _, _, _ :: _, [], _, h, _ => by change equiv_bag _ _ = true at h; simp at h
  | seen, seen', ⟨x, k⟩ :: xs, ⟨x', m⟩ :: xs', hsn, h, hN => by
    change equiv_bag _ _ = true at h
    simp only [equiv_bag, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    have hsn' : EB (⟨x, k⟩ :: seen) (⟨x', k⟩ :: seen') := by
      change equiv_bag _ _ = true
      simp only [equiv_bag, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by trivial, hx⟩, hsn⟩
    simp only [same_counts_with, same_element_eq hs hx seen seen' hsn (by size_omega),
      same_count_eq hs hx xs xs' hr (by size_omega), same_count_eq hs hx ys ys' hy (by size_omega),
      same_counts_eq hs hy _ _ xs xs' hsn' hr (by size_omega)]

theorem same_entry_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {e e' k k' v v' : Value} (he : EV e e') (hk : EV k k') (hv : EV v v') :
    ∀ (ys ys' : List MapEntry), EM ys ys' → sizeOf ys + sizeOf e + sizeOf k + sizeOf v < N →
      same_entry_with O qa P n ys e k v = same_entry_with O qa P n ys' e' k' v'
  | [], [], _, hN => by simp only [same_entry_with]; exact hs v v' e e' (by size_omega) hv he
  | [], _ :: _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_map _ _ = true at h; simp at h
  | ⟨k2, v2⟩ :: ys, ⟨k2', v2'⟩ :: ys', h, hN => by
    change equiv_map _ _ = true at h
    simp only [equiv_map, Bool.and_eq_true] at h
    obtain ⟨⟨hk2, hv2⟩, hr⟩ := h
    simp only [same_entry_with, hs k k' k2 k2' (by size_omega) hk hk2,
      hs v v' v2 v2' (by size_omega) hv hv2, same_entry_eq hs he hk hv ys ys' hr (by size_omega)]

theorem same_key_eq {P : Program} {n : Int} {N : Nat} (hs : SameBelow (O := O) (qa := qa) P n N)
    {k k' : Value} (hk : EV k k') :
    ∀ (ys ys' : List MapEntry), EM ys ys' → sizeOf ys + sizeOf k < N →
      same_key_with O qa P n ys k = same_key_with O qa P n ys' k'
  | [], [], _, _ => by simp only [same_key_with]
  | [], _ :: _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | _ :: _, [], h, _ => by change equiv_map _ _ = true at h; simp at h
  | ⟨k2, v2⟩ :: ys, ⟨k2', v2'⟩ :: ys', h, hN => by
    change equiv_map _ _ = true at h
    simp only [equiv_map, Bool.and_eq_true] at h
    obtain ⟨⟨hk2, _⟩, hr⟩ := h
    simp only [same_key_with, hs k k' k2 k2' (by size_omega) hk hk2,
      same_key_eq hs hk ys ys' hr (by size_omega)]

theorem same_entries_of_eq {P : Program} {n : Int} {N : Nat}
    (hs : SameBelow (O := O) (qa := qa) P n N) {e e' : Value} (he : EV e e')
    {ys ys' : List MapEntry} (hy : EM ys ys') :
    ∀ (seen seen' xs xs' : List MapEntry), EM seen seen' → EM xs xs' →
      sizeOf seen + sizeOf xs + sizeOf ys + sizeOf e < N →
      same_entries_of_with O qa P n seen xs ys e = same_entries_of_with O qa P n seen' xs' ys' e'
  | _, _, [], [], _, _, _ => by simp only [same_entries_of_with]
  | _, _, [], _ :: _, _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | _, _, _ :: _, [], _, h, _ => by change equiv_map _ _ = true at h; simp at h
  | seen, seen', ⟨k, v⟩ :: xs, ⟨k', v'⟩ :: xs', hsn, h, hN => by
    change equiv_map _ _ = true at h
    simp only [equiv_map, Bool.and_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hr⟩ := h
    have hsn' : EM (⟨k, v⟩ :: seen) (⟨k', v'⟩ :: seen') := by
      change equiv_map _ _ = true
      simp only [equiv_map, Bool.and_eq_true]
      exact ⟨⟨hk, hv⟩, hsn⟩
    simp only [same_entries_of_with, same_key_eq hs hk seen seen' hsn (by size_omega),
      same_entry_eq hs he hk hv ys ys' hy (by size_omega),
      same_entries_of_eq hs he hy _ _ xs xs' hsn' hr (by size_omega)]

theorem none2_iff {f f' g g' : Int → Result Value}
    (hf1 : ∀ fuel x, f fuel = .Ok x → ∃ y, f' fuel = .Ok y ∧ EV x y)
    (hf2 : ∀ fuel y, f' fuel = .Ok y → ∃ x, f fuel = .Ok x ∧ EV x y)
    (hg1 : ∀ fuel x, g fuel = .Ok x → ∃ y, g' fuel = .Ok y ∧ EV x y)
    (hg2 : ∀ fuel y, g' fuel = .Ok y → ∃ x, g fuel = .Ok x ∧ EV x y) :
    (∀ fuel x, ¬ f fuel = .Ok x ∧ ¬ g fuel = .Ok x) ↔
    (∀ fuel x, ¬ f' fuel = .Ok x ∧ ¬ g' fuel = .Ok x) := by
  have one : ∀ {a a' b b' : Int → Result Value},
      (∀ fuel y, a' fuel = .Ok y → ∃ x, a fuel = .Ok x ∧ EV x y) →
      (∀ fuel y, b' fuel = .Ok y → ∃ x, b fuel = .Ok x ∧ EV x y) →
      (∀ fuel x, ¬ a fuel = .Ok x ∧ ¬ b fuel = .Ok x) →
      (∀ fuel x, ¬ a' fuel = .Ok x ∧ ¬ b' fuel = .Ok x) := by
    intro a a' b b' ha hb h fuel x
    exact ⟨fun h1 => let ⟨_, hx, _⟩ := ha fuel x h1; (h fuel _).1 hx,
           fun h1 => let ⟨_, hx, _⟩ := hb fuel x h1; (h fuel _).2 hx⟩
  exact ⟨one hf2 hg2, one (fun n x hx => let ⟨y, hy, hxy⟩ := hf1 n x hx; ⟨y, hy, eqv_symm hxy⟩)
    (fun n x hx => let ⟨y, hy, hxy⟩ := hg1 n x hx; ⟨y, hy, eqv_symm hxy⟩)⟩

theorem ok2_exists_iff {f f' g g' : Int → Result Value} {R R' : Value → Value → Prop}
    (hf1 : ∀ fuel x, f fuel = .Ok x → ∃ y, f' fuel = .Ok y ∧ EV x y)
    (hf2 : ∀ fuel y, f' fuel = .Ok y → ∃ x, f fuel = .Ok x ∧ EV x y)
    (hg1 : ∀ fuel x, g fuel = .Ok x → ∃ y, g' fuel = .Ok y ∧ EV x y)
    (hg2 : ∀ fuel y, g' fuel = .Ok y → ∃ x, g fuel = .Ok x ∧ EV x y)
    (hR : ∀ x x' y y', EV x x' → EV y y' → (R x y ↔ R' x' y')) :
    (∃ fuel x y, (f fuel = .Ok x ∧ g fuel = .Ok y) ∧ R x y) ↔
    (∃ fuel x y, (f' fuel = .Ok x ∧ g' fuel = .Ok y) ∧ R' x y) := by
  have one : ∀ {a a' b b' : Int → Result Value} {S S' : Value → Value → Prop},
      (∀ fuel x, a fuel = .Ok x → ∃ y, a' fuel = .Ok y ∧ EV x y) →
      (∀ fuel x, b fuel = .Ok x → ∃ y, b' fuel = .Ok y ∧ EV x y) →
      (∀ x x' y y', EV x x' → EV y y' → (S x y ↔ S' x' y')) →
      (∃ fuel x y, (a fuel = .Ok x ∧ b fuel = .Ok y) ∧ S x y) →
      (∃ fuel x y, (a' fuel = .Ok x ∧ b' fuel = .Ok y) ∧ S' x y) := by
    rintro a a' b b' S S' ha hb hS ⟨fuel, x, y, ⟨h1, h2⟩, hr⟩
    obtain ⟨x', hx', hxx'⟩ := ha fuel x h1
    obtain ⟨y', hy', hyy'⟩ := hb fuel y h2
    exact ⟨fuel, x', y', ⟨hx', hy'⟩, (hS x x' y y' hxx' hyy').mp hr⟩
  exact ⟨one hf1 hg1 hR,
    one (fun n x hx => let ⟨y, hy, hxy⟩ := hf2 n x hx; ⟨y, hy, eqv_symm hxy⟩)
        (fun n x hx => let ⟨y, hy, hxy⟩ := hg2 n x hx; ⟨y, hy, eqv_symm hxy⟩)
        (fun x x' y y' hx hy => (hR x' x y' y (eqv_symm hx) (eqv_symm hy)).symm)⟩

/-- Equivalent values give the same `same_upto_with` answer. -/
theorem same_upto_ev (hO : O.Sound) (hV : RespectsValues O) (hqa : Respecting SQ qa)
    {P : Program} (n : Int) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    same_upto_with O qa P n a b = same_upto_with O qa P n a' b' := by
  have hs : SameBelow (O := O) (qa := qa) P n (sizeOf a + sizeOf b) :=
    fun u u' w w' _ hu hw => same_upto_ev hO hV hqa n hu hw
  have hve : ∀ n, O.value_eq P n a b = O.value_eq P n a' b' := fun n => by
    have := hV.value_eq P n a b a' b'
    simp only [respects_value_eq, show equiv_value a a' = true from ha,
      show equiv_value b b' = true from hb, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at this
    exact this
  have hG : GuardEq qa qa := guardEq_of_resp (fun r r' hr => hqa r r' hr.toSQ) (fun _ _ => rfl)
  conv => lhs; rw [same_upto_with.eq_def]
  conv => rhs; rw [same_upto_with.eq_def]
  by_cases hn : n ≤ 0
  · simp only [hn, dite_true]
  simp only [hn, dite_false]
  revert hve hs
  apply eqv_elim _ _ ha <;> intros <;> rename_i hs hve <;> (try simp only [])
  case scalar v hsc =>
    cases v <;> (simp [scalar] at hsc) <;>
      (simp only [decide_eq_decide, decide_eq_true_eq, hve])
  case tuple vs ws hvs =>
    revert hs
    apply eqv_elim _ _ hb
    case scalar => intros; next v hsc _ => cases v <;> (simp [scalar] at hsc) <;> rfl
    case tuple =>
      intros; next ys ys' hys hs => exact all_same_eq hs vs ws ys ys' hvs hys (by size_omega)
    all_goals (intros; rfl)
  case set t u xs ys _ hxs =>
    revert hs
    apply eqv_elim _ _ hb
    case scalar => intros; next v hsc _ => cases v <;> (simp [scalar] at hsc) <;> rfl
    case set =>
      intros; next zs zs' _ hzs hs =>
        simp only
        rw [same_subset_eq hs hzs xs ys hxs (by size_omega),
          same_subset_eq hs hxs zs zs' hzs (by size_omega)]
    all_goals (intros; rfl)
  case bag t u xs ys _ hxs =>
    revert hs
    apply eqv_elim _ _ hb
    case scalar => intros; next v hsc _ => cases v <;> (simp [scalar] at hsc) <;> rfl
    case bag =>
      intros; next zs zs' _ hzs hs =>
        simp only
        rw [same_counts_eq hs hzs [] [] xs ys (by simp [EB]) hxs (by size_omega),
          same_counts_eq hs hxs [] [] zs zs' (by simp [EB]) hzs (by size_omega)]
    all_goals (intros; rfl)
  case map k t k2 t2 xs ys d e hkk _ hxs hd =>
    revert hs
    apply eqv_elim _ _ hb
    case scalar => intros; next v hsc _ => cases v <;> (simp [scalar] at hsc) <;> rfl
    case map =>
      intros; next zs zs' d2 e2 _ _ hzs hd2 hs =>
        simp only
        rw [hs d e d2 e2 (by size_omega) hd hd2,
          same_entries_of_eq hs hd2 hzs [] [] xs ys (by simp [EM]) hxs (by size_omega),
          same_entries_of_eq hs hd hxs [] [] zs zs' (by simp [EM]) hzs (by size_omega)]
        have hX : (∃ fuel, decide (keys_cover O P fuel k xs zs = .Ok true) = true) ↔
            (∃ fuel, decide (keys_cover O P fuel k2 ys zs' = .Ok true) = true) :=
          exists_congr fun fuel => by rw [keys_cover_ev hV hkk hxs hzs]
        rw [decide_eq_decide.mpr hX]
    all_goals (intros; rfl)
  case prop t ta vars u tb vars2 pairs hp hc =>
    have hpa := ev_prop hp hc
    apply eqv_elim _ _ hb
    case scalar => intros; next v hsc => cases v <;> (simp [scalar] at hsc) <;> rfl
    case prop =>
      intros; next t' ta' vars' u' tb' vars2' pairs' hp' hc' =>
        have hpb := ev_prop hp' hc'
        simp only
        rw [value_holds_ev hqa hpa, value_holds_ev hqa hpb, value_fails_ev hqa hpa,
          value_fails_ev hqa hpb]
    all_goals (intros; rfl)
  case adt c tps vs ws hvs =>
    split
    · simp only [decide_eq_decide, decide_eq_true_eq, hve]
    · revert hs
      apply eqv_elim _ _ hb <;> intros <;> (try rfl)
      case scalar v hsc _ => cases v <;> (simp [scalar] at hsc) <;> rfl
      case adt d tps' ys ys' hys hs =>
        simp only; rw [all_same_eq hs vs ws ys ys' hvs hys (by size_omega)]
  case array vs ws hvs =>
    simp only [decide_eq_decide, decide_eq_true_eq, hve]
  case closure ps1 b1 cta vars ps2 b2 ctb vars2 pairs hj hc =>
    have hfa := ev_closure hj hc
    obtain ⟨xs, -, hxs, -, -⟩ := join_some hj
    have ec : erase_all (O.resolve_all (env_types (.Env cta vars)) (param_types ps1)) =
        erase_all (O.resolve_all (env_types (.Env ctb vars2)) (param_types ps2)) := by
      simp only [env_types]
      rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs]
    apply eqv_elim _ _ hb <;> intros <;> (try rfl)
    case scalar v hsc => cases v <;> (simp [scalar] at hsc) <;> rfl
    case closure qs1 c1 dta dvars qs2 c2 dtb dvars2 dpairs hj' hc' =>
      have hfb := ev_closure hj' hc'
      simp only [decide_eq_decide]
      refine forall_congr' fun vs => ?_
      rw [ec]
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
        decide_eq_false_iff_not]
      refine or_congr Iff.rfl (or_congr ?_ ?_)
      · exact none2_iff
          (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' vs) hx)
          (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' vs) hy)
          (fun m _ hx => apply_fw hV hG.fw m hfb (values_refl' vs) hx)
          (fun m _ hy => apply_bw hV hG.bw m hfb (values_refl' vs) hy)
      · exact ok2_exists_iff
          (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' vs) hx)
          (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' vs) hy)
          (fun m _ hx => apply_fw hV hG.fw m hfb (values_refl' vs) hx)
          (fun m _ hy => apply_bw hV hG.bw m hfb (values_refl' vs) hy)
          fun x x' y y' hx hy => by rw [same_upto_ev hO hV hqa (n - 1) hx hy]
termination_by (n.toNat, sizeOf a + sizeOf b)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.right _ ‹_›
    | exact Prod.Lex.left _ _ (by omega)

theorem rhs_congruent (hO : O.Sound) (hV : RespectsValues O) (hqa : Respecting SQ qa)
    {P : Program} {f g : Value} (hf : EV f g) :
    O.rhsWith qa (.congruent P f) = O.rhsWith qa (.congruent P g) := by
  have hG : GuardEq qa qa := guardEq_of_resp (fun r r' hr => hqa r r' hr.toSQ) (fun _ _ => rfl)
  apply eqv_elim _ _ hf <;> intros <;> (try rfl)
  case closure ps1 b1 cta vars ps2 b2 ctb vars2 pairs hj hc =>
    have hfa := ev_closure hj hc
    obtain ⟨xs, -, hxs, -, -⟩ := join_some hj
    have ec : erase_all (O.resolve_all (env_types (.Env cta vars)) (param_types ps1)) =
        erase_all (O.resolve_all (env_types (.Env ctb vars2)) (param_types ps2)) := by
      simp only [env_types]
      rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs]
    simp only [Oracle.rhsWith, decide_eq_decide]
    refine forall_congr' fun vs => forall_congr' fun ws => ?_
    rw [ec]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_true,
      decide_eq_false_iff_not]
    refine or_congr Iff.rfl (or_congr ?_ ?_)
    · exact none2_iff
        (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' vs) hx)
        (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' vs) hy)
        (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' ws) hx)
        (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' ws) hy)
    · exact ok2_exists_iff
        (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' vs) hx)
        (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' vs) hy)
        (fun m _ hx => apply_fw hV hG.fw m hfa (values_refl' ws) hx)
        (fun m _ hy => apply_bw hV hG.bw m hfa (values_refl' ws) hy)
        fun x x' y y' hx hy => forall_congr' fun k => by
          rw [same_upto_ev hO hV hqa k hx hy]

end

end Stainless.Equivalent
