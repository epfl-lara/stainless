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

theorem pair_ptag {rho : List IdPair} {e f : Expr} {ps : List IdPair}
    (h : pair_expr rho e f = some ps) : ptag e = ptag f := by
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
  {tys : List TypeBinding} {rho : List IdPair} {v1 v2 : List Binding}

theorem all_hold_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (all_hold_with O qa P (.Env tys v1) es) (all_hold_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [all_hold_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_hold_with]
    exact Imp.and (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩) (all_hold_imp H hh es fs h.2)

theorem all_fail_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (all_fail_with O qa P (.Env tys v1) es) (all_fail_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [all_fail_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [all_fail_with]
    exact Imp.and (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩) (all_fail_imp H hf es fs h.2)

theorem some_holds_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (some_holds_with O qa P (.Env tys v1) es) (some_holds_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [some_holds_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_holds_with]
    exact Imp.or (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩)
      (Imp.and (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩) (some_holds_imp H hh hf es fs h.2))

theorem some_fails_imp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) : ∀ (es fs : List Expr),
    G rho v1 v2 (pair_exprs rho es fs) →
    Imp d (some_fails_with O qa P (.Env tys v1) es) (some_fails_with O qa' P (.Env tys v2) fs)
  | [], [], _ => by simp only [some_fails_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, h => by
    simp only [pair_exprs, G.join_iff] at h
    simp only [some_fails_with]
    exact Imp.or (Hp H (hf _ _ _) ⟨rfl, rfl, rho, h.1⟩)
      (Imp.and (Hp H (hh _ _ _) ⟨rfl, rfl, rho, h.1⟩) (some_fails_imp H hh hf es fs h.2))

/-- The membership of equivalent values in equivalent lists, where the answers to their
extensional equalities are ordered. -/
theorem emw_imp {a b : Value}
    (hq : ∀ x y, EV x y → Imp d (qa (.ext_equal P a x)) (qa' (.ext_equal P b y))) :
    ∀ (xs ys : List Value), EVs xs ys →
    Imp d (ext_member_with O qa P xs a) (ext_member_with O qa' P ys b)
  | [], [], _ => by simp only [ext_member_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | x :: xs, y :: ys, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [ext_member_with]
    exact Imp.or (hq x y h.1) (emw_imp hq xs ys h.2)

/-- The inclusion of equivalent lists in equivalent lists, where the answers to the extensional
equalities of their elements are ordered. -/
theorem esw_imp {ys ys' : List Value}
    (hq : ∀ a b x y, EV a b → EV x y → Imp d (qa (.ext_equal P a x)) (qa' (.ext_equal P b y)))
    (hys : EVs ys ys') :
    ∀ (xs xs' : List Value), EVs xs xs' →
    Imp d (ext_subset_with O qa P xs ys) (ext_subset_with O qa' P xs' ys')
  | [], [], _ => by simp only [ext_subset_with]; exact Imp.refl _ _
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | x :: xs, x' :: xs', h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [ext_subset_with]
    exact Imp.and (emw_imp (fun u v hu => hq x x' u v h.1 hu) ys ys' hys) (esw_imp hq hys xs xs' h.2)

/-- A value equivalent to a set is a set of the same type with equivalent elements. -/
theorem ev_set_left {t : Ty} {xs : List Value} {w : Value} (h : EV (.SetV t xs) w) :
    ∃ ys, w = .SetV t ys ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  obtain ⟨ys, rfl, h⟩ := h
  exact ⟨ys, rfl, h⟩

/-- A value that a set is equivalent to is a set of the same type with equivalent elements. -/
theorem ev_set_right {t : Ty} {ys : List Value} {v : Value} (h : EV v (.SetV t ys)) :
    ∃ xs, v = .SetV t xs ∧ EVs xs ys := by
  rw [EV, eqv_iff] at h
  cases v <;> simp only [Inv] at h
  case SetV u xs =>
    obtain ⟨ws, hw, h⟩ := h
    cases hw
    exact ⟨xs, rfl, h⟩
  case TupleV => obtain ⟨_, h, -⟩ := h; cases h
  case ADTV => obtain ⟨_, h, -⟩ := h; cases h
  case ArrayV => obtain ⟨_, h, -⟩ := h; cases h
  case BagV => obtain ⟨_, h, -⟩ := h; cases h
  case MapV => obtain ⟨_, _, h, -⟩ := h; cases h
  case ClosureV ps b env => cases env; obtain ⟨_, _, _, _, h, -⟩ := h; cases h
  case PropV t env => cases env; obtain ⟨_, _, _, h, -⟩ := h; cases h
  all_goals cases h

/-- The bodies of two quantifiers that match, on the same values of their parameters. -/
theorem body_imp {ps qs : List Param} {b c : Expr} {vs : List Value} {k : Env → Expr → Question}
    (hp : G rho v1 v2 (pair_params rho ps qs))
    (hb : G rho v1 v2 (pair_expr (bind_pairs ps qs rho) b c))
    (hk : ∀ w1 w2, GE w1 w2 b c → Imp d (qa (k (.Env tys w1) b)) (qa' (k (.Env tys w2) c))) :
    Imp d
      (match bind_all (param_ids ps) vs with
        | .Ok bs => qa (k (.Env tys (append_env bs v1)) b)
        | _ => false)
      (match bind_all (param_ids qs) vs with
        | .Ok bs => qa' (k (.Env tys (append_env bs v2)) c)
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

theorem sim_prop_holds (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_holds P env e) q') : Sim O polH (.prop_holds P env e) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, rho, hg⟩ := h
  intro d qa qa' H
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
        exact Imp.or (Imp.not (Hn H rfl ⟨rfl, rfl, values_refl' vs, rho, hg.1⟩))
          (body_imp (k := fun env b => .holds P env b) hg.1 hg.2
            fun w1 w2 hw => Hp H rfl ⟨rfl, rfl, hw⟩)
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
      exact Imp.or (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩)
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩, (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩, (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        obtain ⟨ys, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a', base, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (emw_imp (fun x y h =>
          Hp H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨rfl, haa, h⟩) xs ys hxy).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', base, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        obtain ⟨xs, rfl, hxy⟩ := ev_set_right hss
        exact ⟨fuel, a, base, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (emw_imp (fun x y h =>
          Hp H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨rfl, haa, h⟩) xs ys hxy).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, h1, hs1⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨xs', rfl, hxx⟩ := ev_set_left hs1
        obtain ⟨s2, h2, hs2⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        obtain ⟨ys', rfl, hyy⟩ := ev_set_left hs2
        exact ⟨fuel, b1, xs', b2, ys', band_dec'.mpr ⟨⟨h1, h2⟩, (esw_imp (fun a b x y ha h =>
          Hp H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨rfl, ha, h⟩) hyy xs xs' hxx).fw hh⟩⟩
      · rintro rfl ⟨fuel, b1, xs', b2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, h1, hs1⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨xs, rfl, hxx⟩ := ev_set_right hs1
        obtain ⟨s2, h2, hs2⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        obtain ⟨ys, rfl, hyy⟩ := ev_set_right hs2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨h1, h2⟩, (esw_imp (fun a b x y ha h =>
          Hp H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨rfl, ha, h⟩) hyy xs xs' hxx).bw hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_holds_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl


theorem sim_prop_fails (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_fails P env e) q') : Sim O polF (.prop_fails P env e) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, rho, hg⟩ := h
  intro d qa qa' H
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg; exact pair_ptag hps
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.ex (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
        exact Imp.and (Hp H rfl ⟨rfl, rfl, values_refl' vs, rho, hg.1⟩)
          (body_imp (k := fun env b => .fails P env b) hg.1 hg.2
            fun w1 w2 hw => Hp H rfl ⟨rfl, rfl, hw⟩)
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
      exact Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩)
    · exact (G.not_none hg).elim
  case PropNot a =>
    unfold pair_expr at hg
    split at hg
    · simp only [Oracle.rhsWith]
      exact Hp H rfl ⟨rfl, rfl, rho, hg⟩
    · exact (G.not_none hg).elim
  case PropEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2⟩))
    · exact (G.not_none hg).elim
  case PropIf c a b =>
    unfold pair_expr at hg
    split at hg
    · simp only [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      exact Imp.or
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.1⟩))
        (Imp.and (Hp H rfl ⟨rfl, rfl, rho, hg.1⟩) (Hp H rfl ⟨rfl, rfl, rho, hg.2.2⟩))
    · exact (G.not_none hg).elim
  case ExtEquals l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, b, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨b', hb', hbb⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        have hn := (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).bw
        refine ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩, ?_⟩⟩
        cases hq : qa' (.ext_equal P a' b')
        · rfl
        · rw [hn hq] at hh; cases hh
      · rintro rfl ⟨fuel, a', b', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨b, hb, hbb⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        have hn := (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl ⟨rfl, haa, hbb⟩).fw
        refine ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩, ?_⟩⟩
        cases hq : qa (.ext_equal P a b)
        · rfl
        · rw [hn hq] at hh; cases hh
    · exact (G.not_none hg).elim
  case ExtElementOfSet l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, a, base, xs, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a', ha', haa⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨s', hs', hss⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        obtain ⟨ys, rfl, hxy⟩ := ev_set_left hss
        exact ⟨fuel, a', base, ys, band_dec'.mpr ⟨⟨ha', hs'⟩, (Imp.not (emw_imp (fun x y h =>
          Hn H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨rfl, haa, h⟩) xs ys hxy)).fw hh⟩⟩
      · rintro rfl ⟨fuel, a', base, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨a, ha, haa⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨s, hs, hss⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        obtain ⟨xs, rfl, hxy⟩ := ev_set_right hss
        exact ⟨fuel, a, base, xs, band_dec'.mpr ⟨⟨ha, hs⟩, (Imp.not (emw_imp (fun x y h =>
          Hn H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨rfl, haa, h⟩) xs ys hxy)).bw hh⟩⟩
    · exact (G.not_none hg).elim
  case ExtSubsetOf l r =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      simp only [Oracle.rhsWith]
      refine Imp.dec ?_ ?_
      · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, h1, hs1⟩ := (eval_rr hV fuel tys hg.1).ok hab.1
        obtain ⟨xs', rfl, hxx⟩ := ev_set_left hs1
        obtain ⟨s2, h2, hs2⟩ := (eval_rr hV fuel tys hg.2).ok hab.2
        obtain ⟨ys', rfl, hyy⟩ := ev_set_left hs2
        exact ⟨fuel, b1, xs', b2, ys', band_dec'.mpr ⟨⟨h1, h2⟩, (Imp.not (esw_imp (fun a b x y ha h =>
          Hn H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨rfl, ha, h⟩) hyy xs xs' hxx)).fw hh⟩⟩
      · rintro rfl ⟨fuel, b1, xs', b2, ys', hh⟩
        obtain ⟨hab, hh⟩ := band_dec'.mp hh
        obtain ⟨s1, h1, hs1⟩ := (eval_rr hV fuel tys hg.1).ok' hab.1
        obtain ⟨xs, rfl, hxx⟩ := ev_set_right hs1
        obtain ⟨s2, h2, hs2⟩ := (eval_rr hV fuel tys hg.2).ok' hab.2
        obtain ⟨ys, rfl, hyy⟩ := ev_set_right hs2
        exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨h1, h2⟩, (Imp.not (esw_imp (fun a b x y ha h =>
          Hn H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨rfl, ha, h⟩) hyy xs xs' hxx)).bw hh⟩⟩
    · exact (G.not_none hg).elim
  all_goals
    rw [rhs_fails_tag0 (f := f) (by rw [← htag]; rfl)]
    exact Imp.of_eq rfl

end

end Stainless.Equivalent
