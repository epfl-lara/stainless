/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Equivalent values

Inox's semantics defines when two expressions match, up to the names of their bound variables
(`pair_expr`), and when two values are equivalent (`equiv_value`): closures whose lambdas match,
in environments that give equivalent values to the free variables that the match pairs. This
file proves, for Stainless's expressions, patterns and values, that an expression matches
itself, pairing its free variables with themselves (`refl_expr`), so that a value is equivalent
to itself (`eqv_refl`), and states the equivalence of two environments on the variables that a
match pairs (`Rel`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-! ## Pairs of variables -/

@[simp] theorem append_pairs_eq (xs ys : List IdPair) : append_pairs xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append_pairs, ih]

theorem join_some {a b : Option (List IdPair)} {ps : List IdPair}
    (h : join_pairs a b = some ps) : ∃ xs ys, a = some xs ∧ b = some ys ∧ ps = xs ++ ys := by
  cases a <;> cases b <;> simp [join_pairs] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

@[simp] theorem join_some_some (xs ys : List IdPair) :
    join_pairs (some xs) (some ys) = some (xs ++ ys) := by simp [join_pairs]

theorem pairs_if_some {c : Bool} {ps : List IdPair} (h : pairs_if c = some ps) :
    c = true ∧ ps = [] := by
  unfold pairs_if at h; split at h <;> simp_all

@[simp] theorem pairs_if_true : pairs_if true = some [] := by simp [pairs_if]

@[simp] theorem same_binder_refl (b : Option Id) : same_binder b b = true := by
  cases b <;> simp [same_binder]

/-! ## An expression matches itself -/

/-- Pairs of a variable with itself. -/
def Diag (ps : List IdPair) : Prop := ∀ x y, IdPair.IdPair x y ∈ ps → x = y

/-- A match that pairs variables with themselves. -/
def Refl (a : Option (List IdPair)) : Prop := ∃ ps, a = some ps ∧ Diag ps

theorem Diag.nil : Diag [] := by intro x y h; cases h

theorem Diag.cons {ps : List IdPair} (x : Id) (h : Diag ps) : Diag (.IdPair x x :: ps) := by
  intro a b hm
  rcases List.mem_cons.1 hm with hm | hm
  · cases hm; rfl
  · exact h a b hm

theorem Diag.bind {rho : List IdPair} (h : Diag rho) :
    ∀ ps : List Param, Diag (bind_pairs ps ps rho)
  | [] => by simpa [bind_pairs] using h
  | .Param x _ :: ps => by simp only [bind_pairs]; exact Diag.cons x (Diag.bind h ps)

theorem Diag.binder {rho : List IdPair} (h : Diag rho) (b : Option Id) :
    Diag (pair_binder b b rho) := by
  cases b with
  | none => simpa [pair_binder] using h
  | some x => simp only [pair_binder]; exact Diag.cons x h

theorem Refl.nil : Refl (some []) := ⟨[], rfl, Diag.nil⟩

theorem Refl.pairs_if {α : Type} (a : α) [Decidable (a = a)] :
    Refl (pairs_if (decide (a = a))) := by
  simp only [decide_true, pairs_if_true]; exact Refl.nil

theorem Refl.join {a b : Option (List IdPair)} (ha : Refl a) (hb : Refl b) :
    Refl (join_pairs a b) := by
  obtain ⟨xs, rfl, hx⟩ := ha
  obtain ⟨ys, rfl, hy⟩ := hb
  refine ⟨xs ++ ys, by simp, ?_⟩
  intro x y hm
  rcases List.mem_append.1 hm with hm | hm
  · exact hx x y hm
  · exact hy x y hm

theorem Refl.var {rho : List IdPair} (h : Diag rho) (x : Id) : Refl (pair_var rho x x) := by
  induction rho with
  | nil =>
    refine ⟨[.IdPair x x], by simp [pair_var], ?_⟩
    intro a b hm; simp at hm; obtain ⟨rfl, rfl⟩ := hm; rfl
  | cons p rho ih =>
    cases p with
    | IdPair a b =>
      have hab : a = b := h a b List.mem_cons_self
      subst hab
      simp only [pair_var]
      split
      · rename_i hx; subst hx; simp only [decide_true, pairs_if_true]; exact Refl.nil
      · exact ih fun a b hm => h a b (List.mem_cons_of_mem _ hm)

theorem refl_exprs : ∀ (es : List Expr) (rho : List IdPair), Diag rho →
    (∀ e ∈ es, ∀ rho, Diag rho → Refl (pair_expr rho e e)) → Refl (pair_exprs rho es es)
  | [], _, _, _ => by simp only [pair_exprs]; exact Refl.nil
  | e :: es, rho, hd, h => by
    simp only [pair_exprs]
    exact Refl.join (h e List.mem_cons_self rho hd)
      (refl_exprs es rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_entries : ∀ (es : List ExprPair) (rho : List IdPair), Diag rho →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho, Diag rho → Refl (pair_expr rho a a)) ∧ (∀ rho, Diag rho → Refl (pair_expr rho b b))) →
    Refl (pair_entries rho es es)
  | [], _, _, _ => by simp only [pair_entries]; exact Refl.nil
  | .ExprPair a b :: es, rho, hd, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Refl.join (Refl.join (h1.1 rho hd) (h1.2 rho hd))
      (refl_entries es rho hd fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem refl_array_entries : ∀ (es : List ArrayEntry) (rho : List IdPair), Diag rho →
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ rho, Diag rho → Refl (pair_expr rho e e)) →
    Refl (pair_array_entries rho es es)
  | [], _, _, _ => by simp only [pair_array_entries]; exact Refl.nil
  | .ArrayEntry i e :: es, rho, hd, h => by
    simp only [pair_array_entries]
    exact Refl.join ⟨[], by simp [pairs_if], Diag.nil⟩ (Refl.join (h i e List.mem_cons_self rho hd)
      (refl_array_entries es rho hd fun i a ha => h i a (List.mem_cons_of_mem _ ha)))

theorem refl_types : ∀ (ts : List Ty) (rho : List IdPair), Diag rho →
    (∀ t ∈ ts, ∀ rho, Diag rho → Refl (pair_type rho t t)) → Refl (pair_types rho ts ts)
  | [], _, _, _ => by simp only [pair_types]; exact Refl.nil
  | t :: ts, rho, hd, h => by
    simp only [pair_types]
    exact Refl.join (h t List.mem_cons_self rho hd)
      (refl_types ts rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_params : ∀ (ps : List Param) (rho : List IdPair), Diag rho →
    (∀ x t, Param.Param x t ∈ ps → ∀ rho, Diag rho → Refl (pair_type rho t t)) →
    Refl (pair_params rho ps ps)
  | [], _, _, _ => by simp only [pair_params]; exact Refl.nil
  | .Param x t :: ps, rho, hd, h => by
    simp only [pair_params]
    exact Refl.join (h x t List.mem_cons_self rho hd)
      (refl_params ps _ (Diag.cons x hd) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

/-- What `refl_all` proves of a pattern: it matches itself, and binds its variables to
themselves. -/
def PatRefl (p : Pattern) : Prop :=
  (∀ rho, Diag rho → Refl (pair_pattern rho p p)) ∧
  (∀ rho, Diag rho → Diag (binder_pairs p p rho))

theorem refl_patterns : ∀ (ps : List Pattern) (rho : List IdPair), Diag rho →
    (∀ p ∈ ps, PatRefl p) → Refl (pair_patterns rho ps ps)
  | [], _, _, _ => by simp only [pair_patterns]; exact Refl.nil
  | p :: ps, rho, hd, h => by
    simp only [pair_patterns]
    exact Refl.join ((h p List.mem_cons_self).1 rho hd)
      (refl_patterns ps rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem diag_binders : ∀ (ps : List Pattern) (rho : List IdPair), Diag rho →
    (∀ p ∈ ps, PatRefl p) → Diag (binders_pairs ps ps rho)
  | [], _, hd, _ => by simpa [binders_pairs] using hd
  | p :: ps, rho, hd, h => by
    simp only [binders_pairs]
    exact (h p List.mem_cons_self).2 _
      (diag_binders ps rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_guard (g : Option Expr) (rho : List IdPair) (hd : Diag rho)
    (h : ∀ e, g = some e → ∀ rho, Diag rho → Refl (pair_expr rho e e)) :
    Refl (pair_guard rho g g) := by
  cases g with
  | none => simp only [pair_guard]; exact Refl.nil
  | some e => simp only [pair_guard]; exact h e rfl rho hd

theorem refl_cases : ∀ (cs : List MatchCase) (rho : List IdPair), Diag rho →
    (∀ p g r, MatchCase.MatchCase p g r ∈ cs → PatRefl p ∧
      (∀ e, g = some e → ∀ rho, Diag rho → Refl (pair_expr rho e e)) ∧
      (∀ rho, Diag rho → Refl (pair_expr rho r r))) →
    Refl (pair_cases rho cs cs)
  | [], _, _, _ => by simp only [pair_cases]; exact Refl.nil
  | .MatchCase p g r :: cs, rho, hd, h => by
    simp only [pair_cases]
    obtain ⟨hp, hg, hr⟩ := h p g r List.mem_cons_self
    have hi := hp.2 rho hd
    exact Refl.join (hp.1 rho hd) (Refl.join (refl_guard g _ hi hg) (Refl.join (hr _ hi)
      (refl_cases cs rho hd fun a b c ha => h a b c (List.mem_cons_of_mem _ ha))))

/-! ## Sizes of the parts of terms -/

theorem param_size {x : Id} {t : Ty} {ps : List Param} (h : Param.Param x t ∈ ps) :
    sizeOf t < sizeOf ps := by
  have := List.sizeOf_lt_of_mem h
  rw [Param.Param.sizeOf_spec] at this
  omega

theorem pair_size {a b : Expr} {es : List ExprPair} (h : ExprPair.ExprPair a b ∈ es) :
    sizeOf a < sizeOf es ∧ sizeOf b < sizeOf es := by
  have := List.sizeOf_lt_of_mem h
  rw [ExprPair.ExprPair.sizeOf_spec] at this
  omega

theorem entry_size {i : Int} {e : Expr} {es : List ArrayEntry} (h : ArrayEntry.ArrayEntry i e ∈ es) :
    sizeOf e < sizeOf es := by
  have := List.sizeOf_lt_of_mem h
  rw [ArrayEntry.ArrayEntry.sizeOf_spec] at this
  omega

theorem case_size {p : Pattern} {g : Option Expr} {r : Expr} {cs : List MatchCase}
    (h : MatchCase.MatchCase p g r ∈ cs) :
    sizeOf p < sizeOf cs ∧ sizeOf g < sizeOf cs ∧ sizeOf r < sizeOf cs := by
  have := List.sizeOf_lt_of_mem h
  rw [MatchCase.MatchCase.sizeOf_spec] at this
  omega

theorem guard_size {g : Option Expr} {e : Expr} (h : g = some e) : sizeOf e < sizeOf g := by
  subst h; simp

set_option hygiene false in
/-- One step of `refl_all`: the subterms are smaller than `s`. -/
macro "refl_auto" : tactic => `(tactic| repeat' (first
  | exact Refl.nil
  | exact Refl.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true, same_binder_refl, Bool.and_self,
      Bool.and_true, Bool.true_and]; exact Refl.nil)
  | exact Refl.var hd _
  | exact ih.1 _ (by omega) _ hd
  | exact ih.2.1 _ (by omega) _ hd
  | exact ih.2.2.1 _ (by omega) _ hd
  | exact ih.1 _ (by omega) _ (Diag.cons _ hd)
  | exact ih.1 _ (by omega) _ (Diag.bind hd _)
  | exact ih.2.1 _ (by omega) _ (Diag.bind hd _)
  | exact refl_exprs _ _ hd fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact refl_types _ _ hd fun a ha => ih.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact refl_params _ _ hd fun x t ha => ih.2.1 t (by have := param_size ha; omega)
  | exact refl_entries _ _ hd fun a b ha =>
      ⟨ih.1 a (by have := pair_size ha; omega), ih.1 b (by have := pair_size ha; omega)⟩
  | exact refl_array_entries _ _ hd fun i a ha => ih.1 a (by have := entry_size ha; omega)
  | exact refl_patterns _ _ hd fun a ha =>
      ⟨ih.2.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega),
       ih.2.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)⟩
  | exact refl_cases _ _ hd fun p g r ha =>
      ⟨⟨ih.2.2.1 p (by have := case_size ha; omega), ih.2.2.2 p (by have := case_size ha; omega)⟩,
       fun e he => ih.1 e (by have := case_size ha; have := guard_size he; omega),
       ih.1 r (by have := case_size ha; omega)⟩
  | apply Refl.join))

theorem refl_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho, Diag rho → Refl (pair_expr rho e e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho, Diag rho → Refl (pair_type rho t t)) ∧
    (∀ p : Pattern, sizeOf p < s → ∀ rho, Diag rho → Refl (pair_pattern rho p p)) ∧
    (∀ p : Pattern, sizeOf p < s → ∀ rho, Diag rho → Diag (binder_pairs p p rho)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega, fun p hs => by omega,
      fun p hs => by omega⟩
  | succ s ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e hs rho hd
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> refl_auto
    · intro t hs rho hd
      cases t <;> (try simp at hs) <;> unfold pair_type <;> refl_auto
    · intro p hs rho hd
      cases p <;> (try simp at hs) <;> unfold pair_pattern <;> refl_auto
    · intro p hs rho hd
      cases p <;> (try simp at hs) <;> unfold binder_pairs
      all_goals first
        | exact Diag.binder hd _
        | exact Diag.binder (diag_binders _ _ hd fun a ha =>
            ⟨ih.2.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega),
             ih.2.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)⟩) _
        | exact ih.2.2.2 _ (by omega) _ hd

/-- An expression matches itself, pairing its free variables with themselves. -/
theorem refl_expr {rho : List IdPair} (hd : Diag rho) (e : Expr) : Refl (pair_expr rho e e) :=
  (refl_all _).1 e (Nat.lt_succ_self _) rho hd

theorem refl_type {rho : List IdPair} (hd : Diag rho) (t : Ty) : Refl (pair_type rho t t) :=
  (refl_all _).2.1 t (Nat.lt_succ_self _) rho hd

/-! ## The values of paired variables -/

theorem lookup_not_oof (vars : List Binding) (x : Id) : lookup_var vars x ≠ .OutOfFuel := by
  induction vars with
  | nil => simp [lookup_var]
  | cons b vars ih => cases b; simp only [lookup_var]; split <;> simp [ih]

/-- What `equiv_lookup` says of the values of two variables. -/
noncomputable def lk (x y : Id) (r s : Result Value) : Bool :=
  match r, s with
  | .Ok v, .Ok w => equiv_value v w
  | .Stuck, .Stuck => decide (x = y)
  | _, _ => false

theorem unbound_eq (y : Id) (vars : List Binding) :
    unbound y vars = (match lookup_var vars y with | .Stuck => true | _ => false) := by
  induction vars with
  | nil => simp [unbound, lookup_var]
  | cons b vars ih =>
    cases b with
    | Binding z w => by_cases h : y = z <;> simp [unbound, lookup_var, h, ih]

theorem found_eq (v : Value) (y : Id) (vars : List Binding) :
    equiv_found v y vars =
      (match lookup_var vars y with | .Ok w => equiv_value v w | _ => false) := by
  induction vars with
  | nil => unfold equiv_found; simp [lookup_var]
  | cons b vars ih => cases b; unfold equiv_found; simp only [lookup_var]; split <;> simp [*]

theorem lookup_eq (x : Id) (v1 : List Binding) (y : Id) (v2 : List Binding) :
    equiv_lookup x v1 y v2 = lk x y (lookup_var v1 x) (lookup_var v2 y) := by
  induction v1 with
  | nil =>
    unfold equiv_lookup
    simp only [lookup_var, unbound_eq, lk]
    cases lookup_var v2 y <;> simp
  | cons b v1 ih =>
    cases b; unfold equiv_lookup; simp only [lookup_var]
    split
    · simp only [found_eq, lk]; cases lookup_var v2 y <;> simp
    · exact ih

theorem captures_iff (ps : List IdPair) (v1 v2 : List Binding) :
    equiv_captures ps v1 v2 = true ↔
      ∀ x y, IdPair.IdPair x y ∈ ps → equiv_lookup x v1 y v2 = true := by
  induction ps with
  | nil => unfold equiv_captures; simp
  | cons p ps ih =>
    cases p; unfold equiv_captures
    simp only [Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ x y (h | h)
      · cases h; exact h1
      · exact h2 x y h
    · intro h; exact ⟨h _ _ (Or.inl rfl), fun x y hm => h x y (Or.inr hm)⟩

/-! ## A value is equivalent to itself -/

theorem lookup_size {vars : List Binding} {x : Id} {v : Value} (h : lookup_var vars x = .Ok v) :
    sizeOf v < sizeOf vars := by
  induction vars with
  | nil => simp [lookup_var] at h
  | cons b vars ih =>
    cases b
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := ih h; simp; omega

theorem values_refl : ∀ vs : List Value, (∀ v ∈ vs, equiv_value v v = true) →
    equiv_values vs vs = true
  | [], _ => by unfold equiv_values; rfl
  | v :: vs, h => by
    unfold equiv_values
    simp [h v List.mem_cons_self, values_refl vs fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem bag_refl : ∀ xs : List BagEntry,
    (∀ v n, BagEntry.BagEntry v n ∈ xs → equiv_value v v = true) →
    equiv_bag xs xs = true
  | [], _ => by unfold equiv_bag; rfl
  | .BagEntry v n :: xs, h => by
    unfold equiv_bag
    simp [h v n List.mem_cons_self, bag_refl xs fun a n ha => h a n (List.mem_cons_of_mem _ ha)]

theorem map_refl : ∀ xs : List MapEntry,
    (∀ k v, MapEntry.MapEntry k v ∈ xs → equiv_value k k = true ∧ equiv_value v v = true) →
    equiv_map xs xs = true
  | [], _ => by unfold equiv_map; rfl
  | .MapEntry k v :: xs, h => by
    unfold equiv_map
    simp [h k v List.mem_cons_self, map_refl xs fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem lookup_refl (vars : List Binding) (x : Id)
    (h : ∀ v, lookup_var vars x = .Ok v → equiv_value v v = true) :
    equiv_lookup x vars x vars = true := by
  rw [lookup_eq]
  cases hl : lookup_var vars x
  · simp [lk, h _ hl]
  · simp [lk]
  · exact absurd hl (lookup_not_oof _ _)

theorem eqv_refl_k : ∀ (s : Nat) (v : Value), sizeOf v < s → equiv_value v v = true := by
  intro s
  induction s with
  | zero => intro v hs; omega
  | succ s ih =>
    intro v hs
    cases v
    case ClosureV ps b env =>
      cases env with
      | Env tys vars =>
        unfold equiv_value
        obtain ⟨xs, hx, dx⟩ := refl_params ps [] Diag.nil fun x t _ rho hd => refl_type hd t
        obtain ⟨ys, hy, dy⟩ := refl_expr (Diag.bind Diag.nil ps) b
        simp only [hx, hy, join_some_some, decide_true, Bool.true_and]
        rw [captures_iff]
        intro x y hm
        have hxy : x = y := by
          rcases List.mem_append.1 hm with hm | hm
          · exact dx x y hm
          · exact dy x y hm
        subst hxy
        refine lookup_refl _ _ fun v hl => ih v ?_
        have := lookup_size hl
        simp at hs
        omega
    case TupleV vs =>
      simp at hs; unfold equiv_value
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case SetV t xs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case ADTV c tps vs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case BagV t xs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      refine bag_refl _ fun v n hv => ih v ?_
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and, Bool.and_eq_true]
      refine ⟨map_refl _ fun a b hv => ?_, ih d (by omega)⟩
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨ih a (by omega), ih b (by omega)⟩
    all_goals (unfold equiv_value; simp)

/-- A value is equivalent to itself. -/
theorem eqv_refl (v : Value) : equiv_value v v = true := eqv_refl_k _ v (Nat.lt_succ_self _)
