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

theorem Imp.of_fw {a b : Bool} (h : a = true → b = true) : Imp true a b := by simpa [Imp] using h
theorem Imp.of_bw {a b : Bool} (h : b = true → a = true) : Imp false a b := by simpa [Imp] using h

/-- Statements on all the instances and results of two quantifiers are ordered where each
instance of the one that the order concludes is below an instance of the other. -/
theorem Imp.all3' {f g : List Value → Int → Value → Bool}
    {_ : Decidable (∀ vs fuel r, f vs fuel r = true)}
    {_ : Decidable (∀ vs fuel r, g vs fuel r = true)}
    (h1 : d = false → ∀ vs fuel r, ∃ r', Imp d (f vs fuel r) (g vs fuel r'))
    (h2 : d = true → ∀ vs fuel r', ∃ r, Imp d (f vs fuel r) (g vs fuel r')) :
    Imp d (decide (∀ vs fuel r, f vs fuel r = true)) (decide (∀ vs fuel r, g vs fuel r = true)) := by
  refine Imp.dec ?_ ?_
  · rintro rfl h vs fuel r'
    obtain ⟨r, hr⟩ := h2 rfl vs fuel r'
    exact hr.fw (h vs fuel r)
  · rintro rfl h vs fuel r
    obtain ⟨r', hr⟩ := h1 rfl vs fuel r
    exact hr.bw (h vs fuel r')

/-- Where functions are total, the body of a quantifier holds of each instance. -/
def piTotal (qa : Question → Bool) (P : Program) (env : Env) (b : Expr) : Bool :=
  match P with
  | .Program _ _ _ _ _ .PartialFunctions => true
  | .Program _ _ _ _ _ .TotalFunctions => qa (.holds P env b)

open Classical in
/-- An instance of a quantifier, read as a pi type: the result of its body, where it has one at
`fuel`, holds. -/
noncomputable def piInst (O : Oracle) (qa : Question → Bool) (P : Program) (tys : List TypeBinding)
    (v : List Binding) (ps : List Param) (b : Expr) (vs : List Value) (fuel : Int) (r : Value) :
    Bool :=
  match bind_all (param_ids ps) vs with
  | .Ok bs =>
    ((!(decide (eval O P fuel (.Env tys (append_env bs v)) b = .Ok r))) ||
      value_holds_with O qa P r) && piTotal qa P (.Env tys (append_env bs v)) b
  | _ => false

/-- The instances of two quantifiers that match, on the same values of their parameters: a
result of the body of one is equivalent to one of the other, and without a result an instance
is ordered by the truth of its body alone. -/
theorem pi_inst_imp (hV : RespectsValues O) {P : Program} {ps qs : List Param} {b c : Expr}
    {vs : List Value} {fuel : Int}
    (hp : G rho v1 v2 (pair_params rho ps qs))
    (hb : G rho v1 v2 (pair_expr (bind_pairs ps qs rho) b c))
    (hk : ∀ w1 w2, GE w1 w2 b c →
      Imp d (qa (.holds P (.Env tys w1) b)) (qa' (.holds P (.Env tys w2) c)))
    (hv : ∀ r r', EV r r' → Imp d (value_holds_with O qa P r) (value_holds_with O qa' P r')) :
    (d = false → ∀ r, ∃ r',
      Imp d (piInst O qa P tys v1 ps b vs fuel r) (piInst O qa' P tys v2 qs c vs fuel r')) ∧
    (d = true → ∀ r', ∃ r,
      Imp d (piInst O qa P tys v1 ps b vs fuel r) (piInst O qa' P tys v2 qs c vs fuel r')) := by
  have hT : ∀ w1 w2, GE w1 w2 b c →
      Imp d (piTotal qa P (.Env tys w1) b) (piTotal qa' P (.Env tys w2) c) := by
    intro w1 w2 hw
    rcases P with ⟨_, _, _, _, _, _ | _⟩
    · exact Imp.refl _ _
    · exact hk _ _ hw
  obtain ⟨xs, hxs, -⟩ := hp
  have hl := params_length hxs
  obtain ⟨ys, hys, hrel⟩ := hb
  rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
    rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩ <;>
    simp only [piInst, hb1, hb2]
  · have hrr := hrel.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)
    have hw : GE (append_env bs v1) (append_env bs' v2) b c := ⟨_, ys, hys, hrr⟩
    have he := eval_rr (P := P) hV fuel tys (e := b) (f := c) ⟨ys, hys, hrr⟩
    refine ⟨fun hd r => ?_, fun hd r' => ?_⟩
    · by_cases h1 : eval O P fuel (.Env tys (append_env bs v1)) b = .Ok r
      · obtain ⟨r', h2, hr⟩ := he.ok h1
        exact ⟨r', Imp.and (Imp.or (Imp.of_eq (by simp [h1, h2])) (hv _ _ hr)) (hT _ _ hw)⟩
      · subst hd
        refine ⟨r, Imp.of_bw fun h => ?_⟩
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨by simp [h1], (hT _ _ hw).bw h.2⟩
    · by_cases h2 : eval O P fuel (.Env tys (append_env bs' v2)) c = .Ok r'
      · obtain ⟨r, h1, hr⟩ := he.ok' h2
        exact ⟨r, Imp.and (Imp.or (Imp.of_eq (by simp [h1, h2])) (hv _ _ hr)) (hT _ _ hw)⟩
      · subst hd
        refine ⟨r', Imp.of_fw fun h => ?_⟩
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨by simp [h2], (hT _ _ hw).fw h.2⟩
  · exact (hl2 (by omega)).elim
  · exact (hl1 (by omega)).elim
  · exact ⟨fun _ r => ⟨r, Imp.refl _ _⟩, fun _ r => ⟨r, Imp.refl _ _⟩⟩

theorem sim_prop_holds (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QE (.prop_holds P env e) q') : Sim O polH (.prop_holds P env e) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, rho0, hg0⟩ := h
  intro d qa qa' H
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg0; exact pair_ptag hps
  have hg := G.capture_expr hg0
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      unfold pair_expr at hg0
      rw [G.join_iff] at hg0
      have hp := G.capture_params hg0.1
      simp only [Oracle.rhsWith]
      have hi := fun vs fuel => pi_inst_imp (vs := vs) (fuel := fuel) (P := P) (tys := tys) hV
        hg.1 hg.2 (fun w1 w2 hw => Hp H rfl ⟨rfl, rfl, hw⟩)
        (fun r r' hr => vhw_imp H (fun _ _ _ => rfl) hr)
      refine Imp.all3' (fun hd vs fuel r => ?_) (fun hd vs fuel r' => ?_)
      · obtain ⟨r', h⟩ := (hi vs fuel).1 hd r
        exact ⟨r', Imp.or (Imp.not (Hn H rfl ⟨rfl, rfl, values_refl' vs, [], hp⟩)) h⟩
      · obtain ⟨r, h⟩ := (hi vs fuel).2 hd r'
        exact ⟨r, Imp.or (Imp.not (Hn H rfl ⟨rfl, rfl, values_refl' vs, [], hp⟩)) h⟩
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
  obtain ⟨rfl, rfl, rho0, hg0⟩ := h
  intro d qa qa' H
  have htag : ptag e = ptag f := by obtain ⟨ps, hps, -⟩ := hg0; exact pair_ptag hps
  have hg := G.capture_expr hg0
  generalize ([] : List IdPair) = rho at hg
  cases e
  case Forall ps b =>
    unfold pair_expr at hg
    split at hg
    · rw [G.join_iff] at hg
      unfold pair_expr at hg0
      rw [G.join_iff] at hg0
      have hp := G.capture_params hg0.1
      simp only [Oracle.rhsWith]
      refine Imp.ex (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
        exact Imp.and (Hp H rfl ⟨rfl, rfl, values_refl' vs, [], hp⟩)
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
