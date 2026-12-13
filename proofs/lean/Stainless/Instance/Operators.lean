/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Values

/-!
# The same up to type instantiation: the operations on values

The operations of the semantics have results that are the same up to type instantiation on
arguments that are, where the functions of the oracle that compare values do
(`RespectsInstances`). The statements and the proofs are those of `Stainless.Equivalent.Basic`
for equivalent values: the relations are read as Booleans here so that they apply as they are.
-/

namespace Stainless.Instance
open Stainless.Semantics
open Stainless.Equivalent (RR scalar lookup_not_oof lookup_size)

open Classical in
/-- The relations as Booleans. -/
noncomputable def evt (v w : Value) : Bool := decide (EVT v w)
open Classical in
noncomputable def evts (vs ws : List Value) : Bool := decide (EVTs vs ws)
open Classical in
noncomputable def ebt (xs ys : List BagEntry) : Bool := decide (EBT xs ys)
open Classical in
noncomputable def emt (xs ys : List MapEntry) : Bool := decide (EMT xs ys)

abbrev EV (v w : Value) : Prop := evt v w = true
abbrev EVs (vs ws : List Value) : Prop := evts vs ws = true
abbrev EB (xs ys : List BagEntry) : Prop := ebt xs ys = true
abbrev EM (xs ys : List MapEntry) : Prop := emt xs ys = true

theorem ev_iff {v w : Value} : EV v w ↔ EVT v w := by simp [EV, evt]
theorem evs_iff {vs ws : List Value} : EVs vs ws ↔ EVTs vs ws := by simp [EVs, evts]
theorem eb_iff {xs ys : List BagEntry} : EB xs ys ↔ EBT xs ys := by simp [EB, ebt]
theorem em_iff {xs ys : List MapEntry} : EM xs ys ↔ EMT xs ys := by simp [EM, emt]

@[simp] theorem values_nil : evts [] [] = true := evs_iff.2 .nil
@[simp] theorem values_nil_cons (w : Value) (ws : List Value) : evts [] (w :: ws) = false := by
  simp only [evts, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem values_cons_nil (v : Value) (vs : List Value) : evts (v :: vs) [] = false := by
  simp only [evts, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem values_cons (v w : Value) (vs ws : List Value) :
    evts (v :: vs) (w :: ws) = (evt v w && evts vs ws) := by
  rw [Bool.eq_iff_iff]
  simp only [evts, evt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩

@[simp] theorem bag_nil : ebt [] [] = true := eb_iff.2 .nil
@[simp] theorem bag_nil_cons (w : BagEntry) (ws : List BagEntry) : ebt [] (w :: ws) = false := by
  simp only [ebt, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem bag_cons_nil (v : BagEntry) (vs : List BagEntry) : ebt (v :: vs) [] = false := by
  simp only [ebt, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem bag_cons (v w : Value) (n m : Int) (vs ws : List BagEntry) :
    ebt (.BagEntry v n :: vs) (.BagEntry w m :: ws) = ((decide (n = m) && evt v w) && ebt vs ws) := by
  rw [Bool.eq_iff_iff]
  simp only [ebt, evt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => by cases h; exact ⟨⟨rfl, ‹_›⟩, ‹_›⟩, fun ⟨⟨h1, h2⟩, h3⟩ => h1 ▸ .cons h2 h3⟩

@[simp] theorem map_nil : emt [] [] = true := em_iff.2 .nil
@[simp] theorem map_nil_cons (w : MapEntry) (ws : List MapEntry) : emt [] (w :: ws) = false := by
  simp only [emt, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem map_cons_nil (v : MapEntry) (vs : List MapEntry) : emt (v :: vs) [] = false := by
  simp only [emt, decide_eq_false_iff_not]; intro h; cases h
@[simp] theorem map_cons (k v l w : Value) (vs ws : List MapEntry) :
    emt (.MapEntry k v :: vs) (.MapEntry l w :: ws) = ((evt k l && evt v w) && emt vs ws) := by
  rw [Bool.eq_iff_iff]
  simp only [emt, evt, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => by cases h; exact ⟨⟨‹_›, ‹_›⟩, ‹_›⟩, fun ⟨⟨h1, h2⟩, h3⟩ => .cons h1 h2 h3⟩

theorem eqv_refl (v : Value) : EV v v := ev_iff.2 (.refl v)
theorem RR.refl_ev (r : Result Value) : RR EV r r := RR.refl eqv_refl r
theorem values_refl' (vs : List Value) : EVs vs vs := evs_iff.2 (.refl vs)
theorem bag_refl' (xs : List BagEntry) : EB xs xs :=
  eb_iff.2 (ebt_refl xs fun v _ _ => .refl v)
theorem map_refl' (xs : List MapEntry) : EM xs xs :=
  em_iff.2 (emt_refl xs fun k v _ => ⟨.refl k, .refl v⟩)

theorem ev_tuple {vs ws : List Value} (h : EVs vs ws) : EV (.TupleV vs) (.TupleV ws) :=
  ev_iff.2 (.tuple (evs_iff.1 h))
theorem ev_set {t u : Ty} {xs ys : List Value} (h : EVs xs ys) (he : erase t = erase u) :
    EV (.SetV t xs) (.SetV u ys) :=
  ev_iff.2 (.set (evs_iff.1 h) he)
theorem ev_bag {t u : Ty} {xs ys : List BagEntry} (h : EB xs ys) (he : erase t = erase u) :
    EV (.BagV t xs) (.BagV u ys) :=
  ev_iff.2 (.bag (eb_iff.1 h) he)
theorem ev_map {k l t u : Ty} {xs ys : List MapEntry} {d e : Value} (h : EM xs ys)
    (hd : EV d e) (hk : erase k = erase l) (hv : erase t = erase u) :
    EV (.MapV k t xs d) (.MapV l u ys e) :=
  ev_iff.2 (.map (em_iff.1 h) (ev_iff.1 hd) hk hv)
theorem ev_adt {c : Id} {tps : List Ty} {vs ws : List Value} (h : EVs vs ws) :
    EV (.ADTV c tps vs) (.ADTV c tps ws) :=
  ev_iff.2 (.adt (evs_iff.1 h))
theorem ev_array {vs ws : List Value} (h : EVs vs ws) : EV (.ArrayV vs) (.ArrayV ws) :=
  ev_iff.2 (.array (evs_iff.1 h))
theorem ev_prop {S : Scope} {t u : Expr} {tys₁ tys₂ : List TypeBinding}
    {vars₁ vars₂ : List Binding} (h : ER S tys₁ t tys₂ u) (hc : CRT S t u vars₁ vars₂) :
    EV (.PropV t (.Env tys₁ vars₁)) (.PropV u (.Env tys₂ vars₂)) :=
  let ⟨_, _, hv, h1, h2⟩ := hc
  ev_iff.2 (.prop h hv h1 h2)
theorem ev_closure {S : Scope} {ps qs : List Param} {b c : Expr} {tys₁ tys₂ : List TypeBinding}
    {vars₁ vars₂ : List Binding} (hp : PRs S tys₁ ps tys₂ qs)
    (h : ER (S.binds (param_ids ps)) tys₁ b tys₂ c)
    (hc : CRT S (.Lambda ps b) (.Lambda qs c) vars₁ vars₂) :
    EV (.ClosureV ps b (.Env tys₁ vars₁)) (.ClosureV qs c (.Env tys₂ vars₂)) :=
  let ⟨_, _, hv, h1, h2⟩ := hc
  ev_iff.2 (.closure hp h hv h1 h2)

/-- Values that are the same up to type instantiation are the same scalar, or have the same
shape and parts that are the same up to type instantiation. -/
theorem eqv_elim {motive : Value → Value → Prop} (v w : Value) (h : EV v w)
    (scalar : ∀ v, scalar v = true → motive v v)
    (tuple : ∀ vs ws, EVs vs ws → motive (.TupleV vs) (.TupleV ws))
    (closure : ∀ S ps qs b c tys₁ tys₂ vars₁ vars₂, PRs S tys₁ ps tys₂ qs →
      ER (S.binds (param_ids ps)) tys₁ b tys₂ c → CRT S (.Lambda ps b) (.Lambda qs c) vars₁ vars₂ →
      motive (.ClosureV ps b (.Env tys₁ vars₁)) (.ClosureV qs c (.Env tys₂ vars₂)))
    (set : ∀ t u xs ys, EVs xs ys → erase t = erase u → motive (.SetV t xs) (.SetV u ys))
    (bag : ∀ t u xs ys, EB xs ys → erase t = erase u → motive (.BagV t xs) (.BagV u ys))
    (map : ∀ k l t u xs ys d e, EM xs ys → EV d e → erase k = erase l → erase t = erase u →
      motive (.MapV k t xs d) (.MapV l u ys e))
    (adt : ∀ c tps vs ws, EVs vs ws → motive (.ADTV c tps vs) (.ADTV c tps ws))
    (array : ∀ vs ws, EVs vs ws → motive (.ArrayV vs) (.ArrayV ws))
    (prop : ∀ S t u tys₁ tys₂ vars₁ vars₂, ER S tys₁ t tys₂ u → CRT S t u vars₁ vars₂ →
      motive (.PropV t (.Env tys₁ vars₁)) (.PropV u (.Env tys₂ vars₂))) : motive v w := by
  cases ev_iff.1 h with
  | scalar hs => exact scalar _ hs
  | tuple h' => exact tuple _ _ (evs_iff.2 h')
  | closure h1 h2 h3 h4 h5 => exact closure _ _ _ _ _ _ _ _ _ h1 h2 ⟨_, _, h3, h4, h5⟩
  | prop h1 h2 h3 h4 => exact prop _ _ _ _ _ _ _ h1 ⟨_, _, h2, h3, h4⟩
  | set h' he => exact set _ _ _ _ (evs_iff.2 h') he
  | bag h' he => exact bag _ _ _ _ (eb_iff.2 h') he
  | map h1 h2 hk hv => exact map _ _ _ _ _ _ _ _ (em_iff.2 h1) (ev_iff.2 h2) hk hv
  | adt h' => exact adt _ _ _ _ (evs_iff.2 h')
  | array h' => exact array _ _ (evs_iff.2 h')

theorem eqv_scalar_or {v w : Value} (h : EV v w) :
    v = w ∨ (scalar v = false ∧ scalar w = false) := by
  apply eqv_elim _ _ h <;> intros <;> simp [scalar]

/-- The functions of the oracle that compare values give the same answers on values that are the
same up to type instantiation. -/
structure RespectsInstances (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) {a b a' b' : Value}, EVT a a' → EVT b b' →
    O.value_eq P fuel a b = O.value_eq P fuel a' b'
  set_contains : ∀ (P : Program) (fuel : Int) {xs ys : List Value} {v w : Value}, EVTs xs ys →
    EVT v w → O.set_contains P fuel xs v = O.set_contains P fuel ys w
  subset : ∀ (P : Program) (fuel : Int) {xs ys xs' ys' : List Value}, EVTs xs xs' → EVTs ys ys' →
    O.subset P fuel xs ys = O.subset P fuel xs' ys'
  bag_get : ∀ (P : Program) (fuel : Int) {xs ys : List BagEntry} {v w : Value}, EBT xs ys →
    EVT v w → O.bag_get P fuel xs v = O.bag_get P fuel ys w
  map_get : ∀ (P : Program) (fuel : Int) {xs ys : List MapEntry} {k l d e : Value}, EMT xs ys →
    EVT k l → EVT d e → RR EVT (O.map_get P fuel xs k d) (O.map_get P fuel ys l e)

theorem strict1 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Result α)
    (hg : ∀ a, scalar a = false → g a = .Stuck) {a a' : Value} (ha : EV a a') :
    RR R (g a) (g a') := by
  rcases eqv_scalar_or ha with rfl | ⟨h1, h2⟩
  · exact RR.refl hR _
  · rw [hg _ h1, hg _ h2]; exact trivial

theorem strict2 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Value → Result α)
    (hl : ∀ a b, scalar a = false → g a b = .Stuck)
    (hr : ∀ a b, scalar b = false → g a b = .Stuck) {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') : RR R (g a b) (g a' b') := by
  rcases eqv_scalar_or ha with rfl | ⟨h1, h2⟩
  · rcases eqv_scalar_or hb with rfl | ⟨h3, h4⟩
    · exact RR.refl hR _
    · rw [hr _ _ h3, hr _ _ h4]; exact trivial
  · rw [hl _ _ h1, hl _ _ h2]; exact trivial

macro "strict_l " g:ident : tactic =>
  `(tactic| (intro a b h; cases a <;> simp [scalar] at h <;> simp [$g:ident]))
macro "strict_r " g:ident : tactic =>
  `(tactic| (intro a b h; cases b <;> simp [scalar] at h <;> cases a <;> simp [$g:ident]))

/-- Two equivalent values are the same, or the goal is about a function that is stuck on values
that hold other values. -/
macro "by_scalar " hw:ident v:ident w:ident : tactic => `(tactic| (
  rcases eqv_scalar_or $hw with hvw | ⟨h1, h2⟩
  rotate_left
  · cases $v:ident <;> simp [scalar] at h1 <;> cases $w:ident <;> simp [scalar] at h2 <;>
      repeat' (first | exact trivial | split)
  subst hvw))

theorem plus_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_plus a b) (arith_plus a' b') :=
  strict2 eqv_refl _ (by strict_l arith_plus) (by strict_r arith_plus) ha hb
theorem minus_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_minus a b) (arith_minus a' b') :=
  strict2 eqv_refl _ (by strict_l arith_minus) (by strict_r arith_minus) ha hb
theorem times_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_times a b) (arith_times a' b') :=
  strict2 eqv_refl _ (by strict_l arith_times) (by strict_r arith_times) ha hb
theorem div_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_div a b) (arith_div a' b') :=
  strict2 eqv_refl _ (by strict_l arith_div) (by strict_r arith_div) ha hb
theorem rem_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_rem a b) (arith_rem a' b') :=
  strict2 eqv_refl _ (by strict_l arith_rem) (by strict_r arith_rem) ha hb
theorem mod_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_mod a b) (arith_mod a' b') :=
  strict2 eqv_refl _ (by strict_l arith_mod) (by strict_r arith_mod) ha hb
theorem lt_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR Eq (arith_lt a b) (arith_lt a' b') :=
  strict2 (fun _ => rfl) _ (by strict_l arith_lt) (by strict_r arith_lt) ha hb
theorem le_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR Eq (arith_le a b) (arith_le a' b') := by
  have := lt_rr hb ha
  unfold arith_le
  revert this
  cases arith_lt b a <;> cases arith_lt b' a' <;> simp [RR]
theorem neg_rr {a a' : Value} (ha : EV a a') : RR EV (arith_neg a) (arith_neg a') :=
  strict1 eqv_refl _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [arith_neg]) ha
theorem bv_binary_rr (op : BitOp) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (bv_binary op a b) (bv_binary op a' b') :=
  strict2 eqv_refl _ (by strict_l bv_binary) (by strict_r bv_binary) ha hb
theorem bv_cast_rr (w : Int) {a a' : Value} (ha : EV a a') : RR EV (bv_cast a w) (bv_cast a' w) :=
  strict1 eqv_refl (fun a => bv_cast a w)
    (by intro a h; cases a <;> simp [scalar] at h <;> simp [bv_cast]) ha
theorem fp_rel_rr (rel : FPRel) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (fp_rel rel a b) (fp_rel rel a' b') :=
  strict2 eqv_refl _ (by strict_l fp_rel) (by strict_r fp_rel) ha hb
theorem fp_binary_rr (op : FPOp) (rm : RoundingMode) {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') : RR EV (fp_binary op rm a b) (fp_binary op rm a' b') :=
  strict2 eqv_refl _ (by strict_l fp_binary) (by strict_r fp_binary) ha hb
theorem fp_class_rr (k : FPClass) {a a' : Value} (ha : EV a a') :
    RR EV (fp_class k a) (fp_class k a') :=
  strict1 eqv_refl _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [fp_class]) ha
theorem fp_cast_rr (rm : RoundingMode) (e s : Int) {a a' : Value} (ha : EV a a') :
    RR Eq (fp_cast rm e s a) (fp_cast rm e s a') :=
  strict1 (fun _ => rfl) _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [fp_cast]) ha

/-! ## Tuples, constructors, sets, bags and maps -/

theorem nth_rr : ∀ (vs ws : List Value) (i : Int), EVs vs ws → RR EV (nth vs i) (nth ws i)
  | [], [], _, _ => by simp [nth, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | v :: vs, w :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [nth]
    split
    · exact h.1
    · exact nth_rr vs ws _ h.2

theorem select_field_rr (sel : Id) : ∀ (fields : List Param) (vs ws : List Value), EVs vs ws →
    RR EV (select_field fields vs sel) (select_field fields ws sel)
  | [], _, _, _ => by simp [select_field, RR]
  | .Param _ _ :: _, [], [], _ => by simp [select_field, RR]
  | .Param _ _ :: _, [], _ :: _, h => by simp [EVs] at h
  | .Param _ _ :: _, _ :: _, [], h => by simp [EVs] at h
  | .Param f _ :: fs, v :: vs, w :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [select_field]
    split
    · exact h.1
    · exact select_field_rr sel fs vs ws h.2

theorem set_elems_ev {s s' : Value} (h : EV s s') : EVs (set_elems s) (set_elems s') := by
  apply eqv_elim _ _ h <;> intros <;> first
    | exact values_refl' _
    | simp [EVs, set_elems, *]

theorem set_with_ev {s s' : Value} {xs ys : List Value} (h : EV s s') (hx : EVs xs ys) :
    EV (set_with s xs) (set_with s' ys) := by
  apply eqv_elim _ _ h
  case scalar => intro v hv; cases v <;> simp [scalar] at hv <;> simp [EV, set_with, eqv_refl]
  case tuple => intros; exact ev_tuple ‹_›
  case closure => intros; exact ev_closure ‹_› ‹_› ‹_›
  case prop => intros; exact ev_prop ‹_› ‹_›
  case set => intro _ _ _ _ _ he; exact ev_set hx he
  case bag => intro _ _ _ _ _ he; exact ev_bag ‹_› he
  case map => intro _ _ _ _ _ _ _ _ _ _ hk hv; exact ev_map ‹_› ‹_› hk hv
  case adt => intros; exact ev_adt ‹_›
  case array => intros; exact ev_array ‹_›

theorem bag_entries_eb {s s' : Value} (h : EV s s') : EB (bag_entries s) (bag_entries s') := by
  apply eqv_elim _ _ h <;> intros <;> first
    | exact bag_refl' _
    | simp [EB, bag_entries, *]

theorem bag_with_ev {s s' : Value} {xs ys : List BagEntry} (h : EV s s') (hx : EB xs ys) :
    EV (bag_with s xs) (bag_with s' ys) := by
  apply eqv_elim _ _ h
  case scalar => intro v hv; cases v <;> simp [scalar] at hv <;> simp [EV, bag_with, eqv_refl]
  case tuple => intros; exact ev_tuple ‹_›
  case closure => intros; exact ev_closure ‹_› ‹_› ‹_›
  case prop => intros; exact ev_prop ‹_› ‹_›
  case set => intro _ _ _ _ _ he; exact ev_set ‹_› he
  case bag => intro _ _ _ _ _ he; exact ev_bag hx he
  case map => intro _ _ _ _ _ _ _ _ _ _ hk hv; exact ev_map ‹_› ‹_› hk hv
  case adt => intros; exact ev_adt ‹_›
  case array => intros; exact ev_array ‹_›

theorem has_closure_evt_k : ∀ s : Nat,
    (∀ v w, sizeOf v < s → EVT v w → has_closure v = has_closure w) ∧
    (∀ vs ws, sizeOf vs < s → EVTs vs ws → any_has_closure vs = any_has_closure ws)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | s + 1 => by
    have ih := has_closure_evt_k s
    refine ⟨fun v w hs h => ?_, fun vs ws hs h => ?_⟩
    · cases h with
      | scalar => rfl
      | tuple h' =>
        simp only [has_closure]
        exact ih.2 _ _ (by simp at hs; omega) h'
      | adt h' =>
        simp only [has_closure]
        exact ih.2 _ _ (by simp at hs; omega) h'
      | closure => simp [has_closure]
      | prop => simp [has_closure]
      | set => simp [has_closure]
      | bag => simp [has_closure]
      | map => simp [has_closure]
      | array => simp [has_closure]
    · cases h with
      | nil => rfl
      | cons h1 h2 =>
        simp only [any_has_closure]
        rw [ih.1 _ _ (by simp at hs; omega) h1, ih.2 _ _ (by simp at hs; omega) h2]

/-- Values that are the same up to type instantiation both hold a closure, or neither does. -/
theorem has_closure_ev {v w : Value} (h : EV v w) : has_closure v = has_closure w :=
  (has_closure_evt_k _).1 v w (Nat.lt_succ_self _) (ev_iff.1 h)

section
variable {O : Oracle} {P : Program} {fuel : Int} (hR : RespectsInstances O)
include hR

theorem value_eq_eq {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    O.value_eq P fuel a b = O.value_eq P fuel a' b' :=
  hR.value_eq P fuel (ev_iff.1 ha) (ev_iff.1 hb)

theorem set_contains_eq {xs ys : List Value} {v w : Value} (hx : EVs xs ys) (hv : EV v w) :
    O.set_contains P fuel xs v = O.set_contains P fuel ys w :=
  hR.set_contains P fuel (evs_iff.1 hx) (ev_iff.1 hv)

theorem subset_eq {xs ys xs' ys' : List Value} (hx : EVs xs xs') (hy : EVs ys ys') :
    O.subset P fuel xs ys = O.subset P fuel xs' ys' :=
  hR.subset P fuel (evs_iff.1 hx) (evs_iff.1 hy)

theorem bag_get_eq {xs ys : List BagEntry} {v w : Value} (hx : EB xs ys) (hv : EV v w) :
    O.bag_get P fuel xs v = O.bag_get P fuel ys w :=
  hR.bag_get P fuel (eb_iff.1 hx) (ev_iff.1 hv)

theorem map_get_rr {xs ys : List MapEntry} {k l d e : Value} (hx : EM xs ys) (hk : EV k l)
    (hd : EV d e) : RR EV (O.map_get P fuel xs k d) (O.map_get P fuel ys l e) := by
  have := hR.map_get P fuel (em_iff.1 hx) (ev_iff.1 hk) (ev_iff.1 hd)
  revert this
  cases O.map_get P fuel xs k d <;> cases O.map_get P fuel ys l e <;> simp [RR, EV, evt]

theorem set_insert_rr {xs ys : List Value} {v w : Value} (hx : EVs xs ys) (hv : EV v w) :
    RR EVs (set_insert O P fuel xs v) (set_insert O P fuel ys w) := by
  unfold set_insert
  rw [set_contains_eq hR hx hv, has_closure_ev hv]
  split
  · simp [RR, EVs, show evts xs ys = true from hx, show evt v w = true from hv]
  · split
    · split
      · exact hx
      · simp [RR, EVs, show evts xs ys = true from hx, show evt v w = true from hv]
    · exact trivial
    · exact trivial

theorem set_insert_all_rr : ∀ (vs ws xs ys : List Value), EVs xs ys → EVs vs ws →
    RR EVs (set_insert_all O P fuel xs vs) (set_insert_all O P fuel ys ws)
  | [], [], _, _, hx, _ => by simpa [set_insert_all, RR] using hx
  | [], _ :: _, _, _, _, h => by simp [EVs] at h
  | _ :: _, [], _, _, _, h => by simp [EVs] at h
  | v :: vs, w :: ws, xs, ys, hx, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [set_insert_all]
    rr_step (set_insert_rr hR hx h.1) with zs hz
    exact set_insert_all_rr vs ws _ _ hz h.2

theorem set_filter_rr (keep : Bool) {ys ys' : List Value} (hy : EVs ys ys') :
    ∀ (xs xs' : List Value), EVs xs xs' →
      RR EVs (set_filter O P fuel xs ys keep) (set_filter O P fuel xs' ys' keep)
  | [], [], _ => by simp [set_filter, RR, EVs]
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | x :: xs, x' :: xs', h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [set_filter]
    rw [set_contains_eq hR hy h.1]
    split
    · rr_step (set_filter_rr keep hy xs xs' h.2) with zs hz
      split
      · simp [RR, EVs, show evt x x' = true from h.1, show evts _ zs = true from hz]
      · exact hz
    · exact trivial
    · exact trivial

theorem bag_remove_rr {v w : Value} (hv : EV v w) : ∀ (xs ys : List BagEntry), EB xs ys →
    RR EB (bag_remove O P fuel xs v) (bag_remove O P fuel ys w)
  | [], [], _ => by simp [bag_remove, RR, EB]
  | [], _ :: _, h => by simp [EB] at h
  | _ :: _, [], h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_remove]
    rw [value_eq_eq hR hx hv]
    split
    · split
      · exact hr
      · rr_step (bag_remove_rr hv xs ys hr) with zs hz
        simp [RR, EB, hx, show ebt _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem bag_set_rr (n : Int) {xs ys : List BagEntry} {v w : Value} (hx : EB xs ys)
    (hv : EV v w) : RR EB (bag_set O P fuel xs v n) (bag_set O P fuel ys w n) := by
  unfold bag_set
  rr_step (bag_remove_rr hR hv xs ys hx) with zs hz
  split
  · simp [RR, EB, show evt v w = true from hv, show ebt _ zs = true from hz]
  · exact hz

theorem bag_merge_rr (op : BagOp) {ys ys' : List BagEntry} (hy : EB ys ys') :
    ∀ (xs xs' acc acc' : List BagEntry), EB acc acc' → EB xs xs' →
      RR EB (bag_merge O P fuel op acc xs ys) (bag_merge O P fuel op acc' xs' ys')
  | [], [], _, _, ha, _ => by simpa [bag_merge, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EB] at h
  | _ :: _, [], _, _, _, h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry x' m :: xs', acc, acc', ha, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_merge]
    rw [bag_get_eq hR hy hx]
    split
    · rr_step (bag_set_rr hR _ ha hx) with acc2 h2
      exact bag_merge_rr op hy xs xs' _ _ h2 hr
    · exact trivial
    · exact trivial

theorem bag_add_all_rr : ∀ (xs xs' acc acc' : List BagEntry), EB acc acc' → EB xs xs' →
    RR EB (bag_add_all O P fuel acc xs) (bag_add_all O P fuel acc' xs')
  | [], [], _, _, ha, _ => by simpa [bag_add_all, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EB] at h
  | _ :: _, [], _, _, _, h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry x' m :: xs', acc, acc', ha, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_add_all]
    rw [bag_get_eq hR ha hx]
    split
    · rr_step (bag_set_rr hR _ ha hx) with acc2 h2
      exact bag_add_all_rr xs xs' _ _ h2 hr
    · exact trivial
    · exact trivial

theorem map_remove_rr {k l : Value} (hk : EV k l) : ∀ (xs ys : List MapEntry), EM xs ys →
    RR EM (map_remove O P fuel xs k) (map_remove O P fuel ys l)
  | [], [], _ => by simp [map_remove, RR, EM]
  | [], _ :: _, h => by simp [EM] at h
  | _ :: _, [], h => by simp [EM] at h
  | .MapEntry x v :: xs, .MapEntry y w :: ys, h => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hv⟩, hr⟩ := h
    simp only [map_remove]
    rw [value_eq_eq hR hx hk]
    split
    · split
      · exact hr
      · rr_step (map_remove_rr hk xs ys hr) with zs hz
        simp [RR, EM, hx, hv, show emt _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem map_put_rr {xs ys : List MapEntry} {k l v w : Value} (hx : EM xs ys) (hk : EV k l)
    (hv : EV v w) : RR EM (map_put O P fuel xs k v) (map_put O P fuel ys l w) := by
  unfold map_put
  rr_step (map_remove_rr hR hk xs ys hx) with zs hz
  simp [RR, EM, show evt k l = true from hk, show evt v w = true from hv,
    show emt _ zs = true from hz]

theorem map_without_rr {ks ks' : List Value} (hk : EVs ks ks') : ∀ (xs ys : List MapEntry),
    EM xs ys → RR EM (map_without O P fuel xs ks) (map_without O P fuel ys ks')
  | [], [], _ => by simp [map_without, RR, EM]
  | [], _ :: _, h => by simp [EM] at h
  | _ :: _, [], h => by simp [EM] at h
  | .MapEntry x v :: xs, .MapEntry y w :: ys, h => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hv⟩, hr⟩ := h
    simp only [map_without]
    rw [set_contains_eq hR hk hx]
    split
    · rr_step (map_without_rr hk xs ys hr) with zs hz
      split
      · exact hz
      · simp [RR, EM, hx, hv, show emt _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem map_take_rr {xs xs' : List MapEntry} {d d' : Value} (hx : EM xs xs') (hd : EV d d') :
    ∀ (ks ks' : List Value) (acc acc' : List MapEntry), EM acc acc' → EVs ks ks' →
      RR EM (map_take O P fuel acc ks xs d) (map_take O P fuel acc' ks' xs' d')
  | [], [], _, _, ha, _ => by simpa [map_take, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EVs] at h
  | _ :: _, [], _, _, _, h => by simp [EVs] at h
  | k :: ks, k' :: ks', acc, acc', ha, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [map_take]
    rr_step (map_get_rr hR hx h.1 hd) with v' hv
    rr_step (map_put_rr hR ha h.1 hv) with acc2 h2
    exact map_take_rr hx hd ks ks' _ _ h2 h.2

end

/-! ## Arrays and Stainless's other operations -/

theorem values_length_eq : ∀ {vs ws : List Value}, EVs vs ws →
    Semantics.values_length vs = Semantics.values_length ws
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | _ :: vs, _ :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp [Semantics.values_length, values_length_eq h.2]

theorem array_get_rr : ∀ (vs ws : List Value) (i : Int), EVs vs ws →
    RR EV (array_get vs i) (array_get ws i)
  | [], [], _, _ => by simp [array_get, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | v :: vs, w :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [array_get]
    split
    · exact h.1
    · exact array_get_rr vs ws _ h.2

theorem array_set_rr {v w : Value} (hv : EV v w) : ∀ (vs ws : List Value) (i : Int), EVs vs ws →
    RR EVs (array_set vs i v) (array_set ws i w)
  | [], [], _, _ => by simp [array_set, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | x :: vs, y :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [array_set]
    split
    · simp [RR, EVs, show evt v w = true from hv, show evts vs ws = true from h.2]
    · rr_step (array_set_rr hv vs ws _ h.2) with zs hz
      simp [RR, EVs, show evt x y = true from h.1, show evts _ zs = true from hz]

/-- Equivalent entries of a large array: the same indices, with equivalent values. -/
def EE : List ArrayEntryValue → List ArrayEntryValue → Prop
  | [], [] => True
  | .ArrayEntryValue i v :: es, .ArrayEntryValue j w :: fs => i = j ∧ EV v w ∧ EE es fs
  | _, _ => False

theorem entry_at_ev {d d' : Value} (hd : EV d d') (i : Int) : ∀ (es fs : List ArrayEntryValue),
    EE es fs → EV (entry_at es i d) (entry_at fs i d')
  | [], [], _ => by simpa [entry_at] using hd
  | [], _ :: _, h => by cases h
  | .ArrayEntryValue _ _ :: _, [], h => by cases h
  | .ArrayEntryValue j v :: es, .ArrayEntryValue k w :: fs, h => by
    obtain ⟨rfl, hv, hr⟩ := h
    simp only [entry_at]
    split
    · exact hv
    · exact entry_at_ev hd i es fs hr

theorem array_fill_eq (i n : Int) (d : Value) (es : List ArrayEntryValue) :
    array_fill i n d es = if n ≤ i then [] else entry_at es i d :: array_fill (i + 1) n d es := by
  rw [array_fill]; rfl

theorem array_fill_ev {d d' : Value} (hd : EV d d') {es fs : List ArrayEntryValue} (he : EE es fs)
    (n : Int) : ∀ (k : Nat) (i : Int), (n - i).toNat ≤ k →
      EVs (array_fill i n d es) (array_fill i n d' fs)
  | 0, i, hk => by
    rw [array_fill_eq i n d es, array_fill_eq i n d' fs, if_pos (by omega), if_pos (by omega)]
    simp [EVs]
  | k + 1, i, hk => by
    rw [array_fill_eq i n d es, array_fill_eq i n d' fs]
    by_cases h : n ≤ i
    · rw [if_pos h, if_pos h]; simp [EVs]
    · rw [if_neg h, if_neg h]
      simp only [EVs, values_cons, Bool.and_eq_true]
      exact ⟨entry_at_ev hd i es fs he, array_fill_ev hd he n k (i + 1) (by omega)⟩

theorem int_max_rr : ∀ (vs ws : List Value), EVs vs ws → RR EV (int_max vs) (int_max ws)
  | [], [], _ => by simp [int_max, RR]
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | v :: vs, w :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    have ih := int_max_rr vs ws h.2
    rcases eqv_scalar_or h.1 with rfl | ⟨h1, h2⟩
    · cases vs <;> cases ws
      · exact RR.refl_ev _
      · simp [EVs] at h
      · simp [EVs] at h
      · cases v <;> simp only [int_max] <;> try exact trivial
        rr_step ih with m hm
        apply eqv_elim _ _ hm <;> intros <;> first | exact RR.refl_ev _ | exact trivial
    · cases v <;> simp [scalar] at h1 <;> cases w <;> simp [scalar] at h2 <;>
        (cases vs <;> cases ws <;> simp [int_max, RR])

theorem jvm_shift_rr (op : BitOp) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (jvm_shift op a b) (jvm_shift op a' b') :=
  strict2 eqv_refl _ (by strict_l jvm_shift) (by strict_r jvm_shift) ha hb

theorem zero_divisor_eq {b b' : Value} (h : EV b b') : zero_divisor b = zero_divisor b' := by
  rcases eqv_scalar_or h with rfl | ⟨h1, h2⟩
  · rfl
  · cases b <;> simp [scalar] at h1 <;> cases b' <;> simp [scalar] at h2 <;> rfl

theorem append_env_assoc (bs cs us : List Binding) :
    append_env (append_env bs cs) us = append_env bs (append_env cs us) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [append_env, ih]

theorem append_values_ev : ∀ {xs ys : List Value} {zs ws : List Value}, EVs xs ys → EVs zs ws →
    EVs (append_values xs zs) (append_values ys ws)
  | [], [], _, _, _, h => by simpa [append_values] using h
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | _ :: _, _ :: _, _, _, h, hz => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [append_values, EVs, values_cons, Bool.and_eq_true]
    exact ⟨h.1, append_values_ev h.2 hz⟩

theorem unapplied_ev {g g' : Value} (h : EV g g') (n : Int) :
    EVs (unapplied g n) (unapplied g' n) := by
  unfold unapplied
  split
  · simp [EVs, show evt g g' = true from h]
  · apply eqv_elim _ _ h <;> intros <;> first | exact values_refl' _ | assumption | simp [EVs]


end Stainless.Instance
