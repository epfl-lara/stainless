/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Props

/-!
# Simulation: the truth and the failure of propositional terms

The definitions of `prop-holds` and `prop-fails` simulate those of equivalent questions, by the
shape of the term.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The propositional terms, by their shape. -/
def ptag : Expr → Nat
  | .Forall .. => 1
  | .PropAnd _ => 2
  | .PropOr _ => 3
  | .PropImplies .. => 4
  | .PropNot _ => 5
  | .PropEquals .. => 6
  | .PropIf .. => 7
  | .ExtEquals .. => 8
  | .ExtElementOfSet .. => 9
  | .ExtSubsetOf .. => 10
  | _ => 0

theorem pair_ptag {ta tb : List TypeBinding} {rho : List IdPair} {e f : Expr} {ps : List IdPair}
    (h : pair_expr ta tb rho e f = some ps) : ptag e = ptag f := by
  cases e <;> unfold pair_expr at h <;> split at h <;> first | rfl | cases h

section
variable {O : Oracle}

theorem rhs_holds_tag0 {qa : Question → Bool} {P : Program} {env : Env} {f : Expr}
    (h : ptag f = 0) : O.rhsWith qa (.prop_holds P env f) = false := by
  cases f <;> simp [ptag] at h <;> rfl

theorem rhs_fails_tag0 {qa : Question → Bool} {P : Program} {env : Env} {f : Expr}
    (h : ptag f = 0) : O.rhsWith qa (.prop_fails P env f) = false := by
  cases f <;> simp [ptag] at h <;> rfl

variable {d : Bool} {qa qa' : Question → Bool} {pol : Question → Bool} {P : Program}
  {ta tb : List TypeBinding} {rho : List IdPair} {v1 v2 : List Binding}

theorem all_hold_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    Imp d (all_hold_with O qa P (.Env ta v1) es) (all_hold_with O qa' P (.Env tb v2) fs)
  | [], [], _ => by simp only [all_hold_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_hold_with]
    exact Imp.and (Hp H (hh _ _ _) ⟨rfl, rho, h.1⟩) (all_hold_imp H hh es fs h.2)

theorem all_fail_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    Imp d (all_fail_with O qa P (.Env ta v1) es) (all_fail_with O qa' P (.Env tb v2) fs)
  | [], [], _ => by simp only [all_fail_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_fail_with]
    exact Imp.and (Hp H (hf _ _ _) ⟨rfl, rho, h.1⟩) (all_fail_imp H hf es fs h.2)

theorem some_holds_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    Imp d (some_holds_with O qa P (.Env ta v1) es) (some_holds_with O qa' P (.Env tb v2) fs)
  | [], [], _ => by simp only [some_holds_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_holds_with]
    exact Imp.or (Hp H (hh _ _ _) ⟨rfl, rho, h.1⟩)
      (Imp.and (Hp H (hf _ _ _) ⟨rfl, rho, h.1⟩) (some_holds_imp H hh hf es fs h.2))

theorem some_fails_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    Imp d (some_fails_with O qa P (.Env ta v1) es) (some_fails_with O qa' P (.Env tb v2) fs)
  | [], [], _ => by simp only [some_fails_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_fails_with]
    exact Imp.or (Hp H (hf _ _ _) ⟨rfl, rho, h.1⟩)
      (Imp.and (Hp H (hh _ _ _) ⟨rfl, rho, h.1⟩) (some_fails_imp H hh hf es fs h.2))

/-- The bodies of two quantifiers that match, on the same values of their parameters. -/
theorem body_imp {ps qs : List Param} {b c : Expr} {vs : List Value} {k : Env → Expr → Question}
    (hp : G rho v1 v2 (pair_params ta tb rho ps qs))
    (hb : G rho v1 v2 (pair_expr ta tb (bind_pairs ps qs rho) b c))
    (hk : ∀ w1 w2, GE ta tb w1 w2 b c → Imp d (qa (k (.Env ta w1) b)) (qa' (k (.Env tb w2) c))) :
    Imp d
      (match bind_all (param_ids ps) vs with
        | .Ok bs => qa (k (.Env ta (append_env bs v1)) b)
        | _ => false)
      (match bind_all (param_ids qs) vs with
        | .Ok bs => qa' (k (.Env tb (append_env bs v2)) c)
        | _ => false) := by
  obtain ⟨xs, hxs, -⟩ := hp
  have hl := params_length hxs
  obtain ⟨ys, hys, hrel⟩ := hb
  rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩ <;>
    simp only [hb1, hb2]
  · exact hk _ _ ⟨_, ys, hys, hrel.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)⟩
  · exact (hl2 (by omega)).elim
  · exact (hl1 (by omega)).elim
  · exact Imp.refl _ _

/-! ## Respecting answers

The truth of a quantifier reads the evaluation of its body both ways: that its results hold, and
that it doesn't run out of fuel. So it keeps no order of the answers. With answers that answer
equivalent questions alike, the definitions of equivalent propositions are the same. -/

theorem eq_of_imp {a b : Bool} (h : ∀ d, Imp d a b) : a = b := by
  have h1 := h true; have h2 := h false
  cases a <;> cases b <;> simp_all [Imp]

/-- Trimming the environments to the free variables of two expressions that match keeps their
match. -/
theorem G.trim {rho : List IdPair} {v1 v2 : List Binding} {t u : Expr}
    (h : G rho v1 v2 (pair_expr ta tb rho t u)) :
    G [] (sort_bindings (trim_vars t [] v1)) (sort_bindings (trim_vars u [] v2))
      (pair_expr ta tb [] t u) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho (pair_expr ta tb ([] ++ rho) t u) (pair_expr ta tb [] t u) := restr_expr rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  exact ⟨xs0, h0, Rel.of_captures (captures_trim h0 (hrel.captures hcov))⟩

theorem pair_forall (rho : List IdPair) (ps qs : List Param) (b c : Expr) :
    pair_expr ta tb rho (.Forall ps b) (.Forall qs c) =
      join_pairs (pair_params ta tb rho ps qs) (pair_expr ta tb (bind_pairs ps qs rho) b c) := by
  rw (occs := .pos [1]) [pair_expr]

theorem pair_true (rho : List IdPair) :
    pair_expr ta tb rho (.BooleanLiteral true) (.BooleanLiteral true) = some [] := by
  unfold pair_expr; simp [pairs_if]

/-- The parameters of two quantifiers that match, in the environments that their domains read. -/
theorem G.forall_params {rho : List IdPair} {v1 v2 : List Binding} {ps qs : List Param}
    {b c : Expr} (h : G rho v1 v2 (pair_expr ta tb rho (.Forall ps b) (.Forall qs c))) :
    G [] (sort_bindings (trim_vars (.Forall ps (.BooleanLiteral true)) [] v1))
      (sort_bindings (trim_vars (.Forall qs (.BooleanLiteral true)) [] v2))
      (pair_params ta tb [] ps qs) := by
  have hp := (G.join_iff.1 (pair_forall rho ps qs b c ▸ h)).1
  obtain ⟨xs, -, hr⟩ := id hp
  have ht : G rho v1 v2 (pair_expr ta tb rho (.Forall ps (.BooleanLiteral true))
      (.Forall qs (.BooleanLiteral true))) := by
    rw [pair_forall, pair_true]
    exact G.join_iff.2 ⟨hp, ⟨[], rfl, hr.mono fun q hq => by cases hq⟩⟩
  have := G.trim ht
  rw [pair_forall, pair_true] at this
  exact (G.join_iff.1 this).1

theorem ev_set_left {v : Value} {u : Ty} {ys : List Value} (h : EV v (.SetV u ys)) :
    ∃ t xs, v = .SetV t xs ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  cases v
  case SetV t xs =>
    simp only [Inv] at h; obtain ⟨u', ys', h, -, hx⟩ := h; cases h; exact ⟨t, xs, rfl, hx⟩
  case ClosureV ps b env =>
    cases env; simp only [Inv] at h; obtain ⟨_, _, _, _, _, h, -⟩ := h; cases h
  case PropV t env => cases env; simp only [Inv] at h; obtain ⟨_, _, _, _, h, -⟩ := h; cases h
  all_goals (simp only [Inv] at h; first
    | (obtain ⟨_, h, -⟩ := h; cases h; done)
    | (obtain ⟨_, _, h, -⟩ := h; cases h; done)
    | (obtain ⟨_, _, _, _, h, -⟩ := h; cases h; done)
    | cases h)

section
variable {d : Bool} {qa qa' : Question → Bool} {P : Program}
  (hE : ∀ a b a' b', EV a a' → EV b b' →
    Imp d (qa (.ext_equal P a b)) (qa' (.ext_equal P a' b')))
include hE

theorem ext_member_imp : ∀ {xs ys : List Value} {a b : Value}, EVs xs ys → EV a b →
    Imp d (ext_member_with O qa P xs a) (ext_member_with O qa' P ys b)
  | [], [], _, _, _, _ => Imp.refl _ _
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, a, b, h, hab => by
    simp [EVs] at h
    simp only [ext_member_with]
    exact Imp.or (hE _ _ _ _ hab h.1) (ext_member_imp h.2 hab)

theorem ext_subset_imp : ∀ {xs xs' ys ys' : List Value}, EVs xs xs' → EVs ys ys' →
    Imp d (ext_subset_with O qa P xs ys) (ext_subset_with O qa' P xs' ys')
  | [], [], _, _, _, _ => Imp.refl _ _
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | x :: xs, x' :: xs', ys, ys', h, hy => by
    simp [EVs] at h
    simp only [ext_subset_with]
    exact Imp.and (ext_member_imp hE hy h.1) (ext_subset_imp h.2 hy)

end

theorem rr_oof_iff {r s : Result Value} (h : RR EV r s) : r = .OutOfFuel ↔ s = .OutOfFuel := by
  cases r <;> cases s <;> simp_all [RR]

/-- An order on statements, in one direction or the other. -/
def PImp (d : Bool) (A B : Prop) : Prop := (d = true → A → B) ∧ (d = false → B → A)

open Classical in
/-- The instances of the bodies of two quantifiers, at each fuel and result, are ordered where
the bodies give equivalent results. -/
theorem forall_ok_imp {d : Bool} {E1 E2 : Int → Result Value} (hrr : ∀ n, RR EV (E1 n) (E2 n))
    {f1 f2 : Value → Bool} (hf : ∀ v w, EV v w → Imp d (f1 v) (f2 w)) {M1 M2 : Bool}
    (hM : Imp d M1 M2) :
    PImp d (∀ (fuel : Int) (r : Value), (((!decide (E1 fuel = .Ok r)) || f1 r) && M1) = true)
      (∀ (fuel : Int) (r : Value), (((!decide (E2 fuel = .Ok r)) || f2 r) && M2) = true) := by
  refine ⟨?_, ?_⟩
  · rintro rfl h fuel r
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨?_, hM.fw (h 0 .UnitV).2⟩
    by_cases he : E2 fuel = .Ok r
    · obtain ⟨a, ha, hav⟩ := (hrr fuel).ok_r he
      exact .inr ((hf a r hav).fw ((h fuel a).1.resolve_left (fun hn => hn ha)))
    · exact .inl he
  · rintro rfl h fuel r
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h ⊢
    refine ⟨?_, hM.bw (h 0 .UnitV).2⟩
    by_cases he : E1 fuel = .Ok r
    · obtain ⟨a, ha, hav⟩ := (hrr fuel).ok he
      exact .inr ((hf r a hav).bw ((h fuel a).1.resolve_left (fun hn => hn ha)))
    · exact .inl he

open Classical in
/-- Statements on all the parameters of a quantifier, which consult their typing negatively. -/
theorem Imp.guarded {α : Type} {d : Bool} {p1 p2 : α → Bool} {X1 X2 : α → Int → Value → Bool}
    (hp : ∀ a, Imp (!d) (p1 a) (p2 a))
    (hX : ∀ a, p1 a = true → p2 a = true →
      PImp d (∀ fuel r, X1 a fuel r = true) (∀ fuel r, X2 a fuel r = true))
    {_ : Decidable (∀ a fuel r, ((!p1 a) || X1 a fuel r) = true)}
    {_ : Decidable (∀ a fuel r, ((!p2 a) || X2 a fuel r) = true)} :
    Imp d (decide (∀ a fuel r, ((!p1 a) || X1 a fuel r) = true))
      (decide (∀ a fuel r, ((!p2 a) || X2 a fuel r) = true)) := by
  refine Imp.dec ?_ ?_
  · rintro rfl h a fuel r
    cases h2 : p2 a
    · rfl
    have h1 : p1 a = true := (hp a).bw h2
    have hx := (hX a h1 h2).1 rfl fun fuel r => by
      have := h a fuel r; rw [h1] at this; simpa using this
    rw [hx fuel r]; simp
  · rintro rfl h a fuel r
    cases h1 : p1 a
    · rfl
    have h2 : p2 a = true := (hp a).fw h1
    have hx := (hX a h1 h2).2 rfl fun fuel r => by
      have := h a fuel r; rw [h2] at this; simpa using this
    rw [hx fuel r]; simp

theorem sim_prop_holds (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_holds P env e) q') : Sim O polH (.prop_holds P env e) q' := by
  intro d qa qa' HG H
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, rho0, hg0⟩ := h
  have hg := G.trim hg0
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rename_i qs c
      have hF := G.forall_params hg0
      rw [G.join_iff] at hg
      simp only [Oracle.rhsWith, capture]
      refine Imp.guarded (fun vs => ?_) fun vs _ _ => ?_
      · exact Hn H rfl ⟨rfl, values_refl' vs, [], hF⟩
      obtain ⟨xs, hxs, -⟩ := hg.1
      have hl := params_length hxs
      obtain ⟨ys, hys, hrel⟩ := hg.2
      rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
        rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩ <;>
        simp only [hb1, hb2]
      · have hw : G _ _ _ (pair_expr _ _ _ b c) :=
          ⟨ys, hys, hrel.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)⟩
        have hrr := fun n => eval_rr_g (P := P) hV HG n ta tb hw
        obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
        cases ft
        · refine forall_ok_imp hrr (fun v w h => vhw_imp H (fun _ _ _ => rfl) h) (Imp.of_eq ?_)
          refine decide_eq_decide.2 (exists_congr fun n => ?_)
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact not_congr (rr_oof_iff (hrr n))
        · refine forall_ok_imp hrr (fun v w h => vhw_imp H (fun _ _ _ => rfl) h) ?_
          exact Hp H (r := .holds _ _ b) (r' := .holds _ _ c) rfl ⟨rfl, _, hw⟩
      · exact (hl2 (by omega)).elim
      · exact (hl1 (by omega)).elim
      · exact ⟨fun _ h => h, fun _ h => h⟩
    · exact (G.not_none hg).elim
  case PropAnd es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact all_hold_imp H (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropOr es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact some_holds_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropImplies l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or (Hp H rfl ⟨rfl, rho, hg.1⟩)
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩,
          (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩,
          (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        obtain ⟨u, ys, rfl, -, hxy⟩ := (eqv_iff _ _).1 hss
        exact ⟨fuel, a', u, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (ext_member_imp (fun _ _ _ _ h1 h2 => Hp H rfl ⟨rfl, h1, h2⟩) hxy haa).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', u, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        obtain ⟨t, xs, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a, t, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (ext_member_imp (fun _ _ _ _ h1 h2 => Hp H rfl ⟨rfl, h1, h2⟩) hxy haa).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        obtain ⟨u1, xs', rfl, -, hx⟩ := (eqv_iff _ _).1 h1
        obtain ⟨u2, ys', rfl, -, hy⟩ := (eqv_iff _ _).1 h2
        exact ⟨fuel, u1, xs', u2, ys', band_dec'.mpr ⟨⟨hs1, hs2⟩, (ext_subset_imp (fun _ _ _ _ h1 h2 => Hp H rfl ⟨rfl, h1, h2⟩) hx hy).fw hh⟩⟩
      · rintro rfl ⟨fuel, u1, xs', u2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        obtain ⟨b1, xs, rfl, hx⟩ := ev_set_left h1
        obtain ⟨b2, ys, rfl, hy⟩ := ev_set_left h2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
          (ext_subset_imp (fun _ _ _ _ h1 h2 => Hp H rfl ⟨rfl, h1, h2⟩) hx hy).bw hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_holds_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl


theorem sim_prop_fails (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_fails P env e) q') : Sim O polF (.prop_fails P env e) q' := by
  intro d qa qa' HG H
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, rho0, hg0⟩ := h
  have hg := G.trim hg0
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rename_i qs c
      have hF := G.forall_params hg0
      rw [G.join_iff] at hg
      simp only [Oracle.rhsWith, capture]
      refine Imp.ex (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
        exact Imp.and (Hp H rfl ⟨rfl, values_refl' vs, [], hF⟩)
          (body_imp (k := fun env b => .fails P env b) hg.1 hg.2
            fun w1 w2 hw => Hp H rfl ⟨rfl, hw⟩)
    · exact (G.not_none hg).elim
  case PropAnd es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact some_fails_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropOr es =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact all_fail_imp H (fun _ _ _ => rfl) _ _ hg
    · exact (G.not_none hg).elim
  case PropImplies l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩)
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩,
          (Imp.not (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩)).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩,
          (Imp.not (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩)).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        obtain ⟨u, ys, rfl, -, hxy⟩ := (eqv_iff _ _).1 hss
        exact ⟨fuel, a', u, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (Imp.not (ext_member_imp (fun _ _ _ _ h1 h2 => Hn H rfl ⟨rfl, h1, h2⟩) hxy haa)).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', u, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        obtain ⟨t, xs, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a, t, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (Imp.not (ext_member_imp (fun _ _ _ _ h1 h2 => Hn H rfl ⟨rfl, h1, h2⟩) hxy haa)).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok hab.2
        obtain ⟨u1, xs', rfl, -, hx⟩ := (eqv_iff _ _).1 h1
        obtain ⟨u2, ys', rfl, -, hy⟩ := (eqv_iff _ _).1 h2
        exact ⟨fuel, u1, xs', u2, ys', band_dec'.mpr ⟨⟨hs1, hs2⟩, (Imp.not (ext_subset_imp (fun _ _ _ _ h1 h2 => Hn H rfl ⟨rfl, h1, h2⟩) hx hy)).fw hh⟩⟩
      · rintro rfl ⟨fuel, u1, xs', u2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, hs1, h1⟩ := (eval_rr_g hV HG fuel ta tb hg.1).ok_r hab.1
        obtain ⟨s2, hs2, h2⟩ := (eval_rr_g hV HG fuel ta tb hg.2).ok_r hab.2
        obtain ⟨b1, xs, rfl, hx⟩ := ev_set_left h1
        obtain ⟨b2, ys, rfl, hy⟩ := ev_set_left h2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
          (Imp.not (ext_subset_imp (fun _ _ _ _ h1 h2 => Hn H rfl ⟨rfl, h1, h2⟩) hx hy)).bw hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_fails_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl

end

end Stainless.Equivalent
