/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Types
import Stainless.Instance.Restrict

/-!
# The same up to type instantiation: the questions of truth

The definitions of the questions of the truth and the failure of a proposition simulate those of
the questions that are the same up to type instantiation.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

section
variable {O : Oracle} {P : Program}

theorem eval_rr (hO : O.Sound) (hR : RespectsInstances O) (hP : NoModel P) (n : Int) {e f : Expr}
    {S : Scope} {t1 t2 : List TypeBinding} {v1 v2 : List Binding} (h : ER S t1 e t2 f)
    (hr : VRT S v1 v2) : RR EV (eval O P n (.Env t1 v1) e) (eval O P n (.Env t2 v2) f) :=
  eval_instance_k hO hR hP _ n (Nat.le_refl _) e f S t1 t2 v1 v2 h hr

theorem apply_rr' (hO : O.Sound) (hR : RespectsInstances O) (hP : NoModel P) (n : Int)
    {f g : Value} {vs ws : List Value} (hf : EV f g) (hv : EVs vs ws) :
    RR EV (apply O P n f vs) (apply O P n g ws) :=
  apply_rr (fun _ => eval_instance_k hO hR hP _ (n - 1) (Nat.le_refl _)) hf hv

theorem call_rr' (hO : O.Sound) (hR : RespectsInstances O) (hP : NoModel P) (n : Int) (f : Id)
    {tps₁ tps₂ : List Ty} {tenv₁ tenv₂ : List TypeBinding}
    (ht : TRs Scope.all tenv₁ tps₁ tenv₂ tps₂) {vs ws : List Value} (hv : EVs vs ws) :
    RR EV (call O P n f tps₁ tenv₁ vs) (call O P n f tps₂ tenv₂ ws) :=
  call_rr (fun _ => eval_instance_k hO hR hP _ (n - 1) (Nat.le_refl _)) f ht hv

end

section
variable {O : Oracle} {d : Bool} {qa qa' : Question → Bool} {pol : Question → Bool}

theorem vhw_imp {P : Program} (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hpol : ∀ P env t, pol (.prop_holds P env t) = true) (hP : NoModel P) {v w : Value}
    (h : EV v w) : Imp d (value_holds_with O qa P v) (value_holds_with O qa' P w) := by
  apply eqv_elim _ _ h
  case scalar =>
    intro v hs
    cases v <;> simp [scalar] at hs <;> simp only [value_holds_with] <;> exact Imp.refl _ _
  case prop =>
    intro S t u tys₁ tys₂ vars₁ vars₂ ht hc
    simp only [value_holds_with]
    exact Hp H (hpol _ _ _) ⟨⟨rfl, hP⟩, _, er_restrict ht _ (Scope.keeps_restrict _ _ _), hc.vrt⟩
  all_goals intros; simp only [value_holds_with]; exact Imp.refl _ _

theorem vfw_imp {P : Program} (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hpol : ∀ P env t, pol (.prop_fails P env t) = true) (hP : NoModel P) {v w : Value}
    (h : EV v w) : Imp d (value_fails_with O qa P v) (value_fails_with O qa' P w) := by
  apply eqv_elim _ _ h
  case scalar =>
    intro v hs
    cases v <;> simp [scalar] at hs <;> simp only [value_fails_with] <;> exact Imp.refl _ _
  case prop =>
    intro S t u tys₁ tys₂ vars₁ vars₂ ht hc
    simp only [value_fails_with]
    exact Hp H (hpol _ _ _) ⟨⟨rfl, hP⟩, _, er_restrict ht _ (Scope.keeps_restrict _ _ _), hc.vrt⟩
  all_goals intros; simp only [value_fails_with]; exact Imp.refl _ _

theorem sim_holds (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QS (.holds P env e) q') : SimS O pos (.holds P env e) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, S, hg, hr⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, v, hh⟩
    obtain ⟨hv, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := (eval_rr hO hR hP fuel hg hr).ok hv
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vhw_imp H (fun _ _ _ => rfl) hP hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨v, hv, hvw⟩ := (eval_rr hO hR hP fuel hg hr).ok' hw
    exact ⟨fuel, v, band_dec.mpr ⟨hv, (vhw_imp H (fun _ _ _ => rfl) hP hvw).bw hh⟩⟩

theorem sim_fails (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env} {e : Expr}
    {q' : Question} (h : QS (.fails P env e) q') : SimS O pos (.fails P env e) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, S, hg, hr⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, v, hh⟩
    obtain ⟨hv, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := (eval_rr hO hR hP fuel hg hr).ok hv
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vfw_imp H (fun _ _ _ => rfl) hP hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨v, hv, hvw⟩ := (eval_rr hO hR hP fuel hg hr).ok' hw
    exact ⟨fuel, v, band_dec.mpr ⟨hv, (vfw_imp H (fun _ _ _ => rfl) hP hvw).bw hh⟩⟩

theorem sim_invariant (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {v : Value} {q' : Question}
    (h : QS (.invariant_holds P f args tenv v) q') :
    SimS O pos (.invariant_holds P f args tenv v) q' := by
  cases q' <;> try exact h.elim
  obtain ⟨⟨rfl, hP⟩, rfl, ht, hv⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  rename_i w0
  have hvs : EVs [v] [w0] := by simpa [EVs] using hv
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, r, hh⟩
    obtain ⟨hr, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := (call_rr' hO hR hP fuel f ht hvs).ok hr
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vhw_imp H (fun _ _ _ => rfl) hP hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨r, hr, hvw⟩ := (call_rr' hO hR hP fuel f ht hvs).ok' hw
    exact ⟨fuel, r, band_dec.mpr ⟨hr, (vhw_imp H (fun _ _ _ => rfl) hP hvw).bw hh⟩⟩

/-! ## Propositional terms -/

variable {P : Program} {S : Scope} {t1 t2 : List TypeBinding} {v1 v2 : List Binding}

theorem all_hold_imp (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true) (hP : NoModel P) (hr : VRT S v1 v2) :
    ∀ {es fs : List Expr}, ERs S t1 es t2 fs →
    Imp d (all_hold_with O qa P (.Env t1 v1) es) (all_hold_with O qa' P (.Env t2 v2) fs)
  | _, _, .nil => by simp only [all_hold_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [all_hold_with]
    exact Imp.and (Hp H (hh _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩) (all_hold_imp H hh hP hr h2)

theorem all_fail_imp (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hf : ∀ P env t, pol (.fails P env t) = true) (hP : NoModel P) (hr : VRT S v1 v2) :
    ∀ {es fs : List Expr}, ERs S t1 es t2 fs →
    Imp d (all_fail_with O qa P (.Env t1 v1) es) (all_fail_with O qa' P (.Env t2 v2) fs)
  | _, _, .nil => by simp only [all_fail_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [all_fail_with]
    exact Imp.and (Hp H (hf _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩) (all_fail_imp H hf hP hr h2)

theorem some_holds_imp (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) (hP : NoModel P) (hr : VRT S v1 v2) :
    ∀ {es fs : List Expr}, ERs S t1 es t2 fs →
    Imp d (some_holds_with O qa P (.Env t1 v1) es) (some_holds_with O qa' P (.Env t2 v2) fs)
  | _, _, .nil => by simp only [some_holds_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [some_holds_with]
    exact Imp.or (Hp H (hh _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩)
      (Imp.and (Hp H (hf _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩) (some_holds_imp H hh hf hP hr h2))

theorem some_fails_imp (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hh : ∀ P env t, pol (.holds P env t) = true)
    (hf : ∀ P env t, pol (.fails P env t) = true) (hP : NoModel P) (hr : VRT S v1 v2) :
    ∀ {es fs : List Expr}, ERs S t1 es t2 fs →
    Imp d (some_fails_with O qa P (.Env t1 v1) es) (some_fails_with O qa' P (.Env t2 v2) fs)
  | _, _, .nil => by simp only [some_fails_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [some_fails_with]
    exact Imp.or (Hp H (hf _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩)
      (Imp.and (Hp H (hh _ _ _) ⟨⟨rfl, hP⟩, S, h1, hr⟩) (some_fails_imp H hh hf hP hr h2))

/-- The bodies of two quantifiers, on the same values of their parameters. -/
theorem body_imp {ps qs : List Param} {b c : Expr} {vs : List Value} {k : Env → Expr → Question}
    (hp : PRs S t1 ps t2 qs) (hr : VRT S v1 v2)
    (hk : ∀ w1 w2, VRT (S.binds (param_ids ps)) w1 w2 →
      Imp d (qa (k (.Env t1 w1) b)) (qa' (k (.Env t2 w2) c))) :
    Imp d
      (match bind_all (param_ids ps) vs with
        | .Ok bs => qa (k (.Env t1 (append_env bs v1)) b)
        | _ => false)
      (match bind_all (param_ids qs) vs with
        | .Ok bs => qa' (k (.Env t2 (append_env bs v2)) c)
        | _ => false) := by
  rw [← hp.ids]
  cases hb : bind_all (param_ids ps) vs <;> simp only []
  · exact hk _ _ (hr.binds _ (EVTs.refl vs) hb hb)
  · exact Imp.refl _ _
  · exact Imp.refl _ _

/-- The instances of two quantifiers, on the same values of their parameters, read as pi types:
a result of the body of one is the same up to type instantiation as one of the other, and
without a result an instance is ordered by the truth of its body alone. -/
theorem pi_inst_imp (hO : O.Sound) (hR : RespectsInstances O) {P : Program} (hP : NoModel P)
    {ps qs : List Param} {b c : Expr} {vs : List Value} {fuel : Int}
    (hp : PRs S t1 ps t2 qs) (hr : VRT S v1 v2) (hb : ER (S.binds (param_ids ps)) t1 b t2 c)
    (hk : ∀ w1 w2, VRT (S.binds (param_ids ps)) w1 w2 →
      Imp d (qa (.holds P (.Env t1 w1) b)) (qa' (.holds P (.Env t2 w2) c)))
    (hv : ∀ r r', EV r r' → Imp d (value_holds_with O qa P r) (value_holds_with O qa' P r')) :
    (d = false → ∀ r, ∃ r',
      Imp d (piInst O qa P t1 v1 ps b vs fuel r) (piInst O qa' P t2 v2 qs c vs fuel r')) ∧
    (d = true → ∀ r', ∃ r,
      Imp d (piInst O qa P t1 v1 ps b vs fuel r) (piInst O qa' P t2 v2 qs c vs fuel r')) := by
  have hT : ∀ w1 w2, VRT (S.binds (param_ids ps)) w1 w2 →
      Imp d (piTotal qa P (.Env t1 w1) b) (piTotal qa' P (.Env t2 w2) c) := by
    intro w1 w2 hw
    rcases P with ⟨_, _, _, _, _, _ | _⟩
    · exact Imp.refl _ _
    · exact hk _ _ hw
  simp only [piInst]
  rw [← hp.ids]
  cases hbs : bind_all (param_ids ps) vs <;> simp only []
  case Ok bs =>
    have hw := hr.binds _ (EVTs.refl vs) hbs hbs
    have he := eval_rr hO hR hP fuel hb hw
    refine ⟨fun hd r => ?_, fun hd r' => ?_⟩
    · by_cases h1 : eval O P fuel (.Env t1 (append_env bs v1)) b = .Ok r
      · obtain ⟨r', h2, hrr⟩ := he.ok h1
        exact ⟨r', Imp.and (Imp.or (Imp.of_eq (by simp [h1, h2])) (hv _ _ hrr)) (hT _ _ hw)⟩
      · subst hd
        refine ⟨r, Imp.of_bw fun h => ?_⟩
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨by simp [h1], (hT _ _ hw).bw h.2⟩
    · by_cases h2 : eval O P fuel (.Env t2 (append_env bs v2)) c = .Ok r'
      · obtain ⟨r, h1, hrr⟩ := he.ok' h2
        exact ⟨r, Imp.and (Imp.or (Imp.of_eq (by simp [h1, h2])) (hv _ _ hrr)) (hT _ _ hw)⟩
      · subst hd
        refine ⟨r', Imp.of_fw fun h => ?_⟩
        simp only [Bool.and_eq_true] at h ⊢
        exact ⟨by simp [h2], (hT _ _ hw).fw h.2⟩
  all_goals exact ⟨fun _ r => ⟨r, Imp.refl _ _⟩, fun _ r => ⟨r, Imp.refl _ _⟩⟩

/-- The membership of values in lists that are the same up to type instantiation, where the
answers to their extensional equalities are ordered. -/
theorem ext_member_imp {a b : Value}
    (hq : ∀ x y, EV x y → Imp d (qa (.ext_equal P a x)) (qa' (.ext_equal P b y))) :
    ∀ {xs ys : List Value}, EVTs xs ys →
    Imp d (ext_member_with O qa P xs a) (ext_member_with O qa' P ys b)
  | _, _, .nil => by simp only [ext_member_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [ext_member_with]
    exact Imp.or (hq _ _ (ev_iff.2 h1)) (ext_member_imp hq h2)

/-- The inclusion of lists in lists, both the same up to type instantiation, where the answers to
the extensional equalities of their elements are ordered. -/
theorem ext_subset_imp {ys ys' : List Value}
    (hq : ∀ a b x y, EV a b → EV x y → Imp d (qa (.ext_equal P a x)) (qa' (.ext_equal P b y)))
    (hys : EVTs ys ys') :
    ∀ {xs xs' : List Value}, EVTs xs xs' →
    Imp d (ext_subset_with O qa P xs ys) (ext_subset_with O qa' P xs' ys')
  | _, _, .nil => by simp only [ext_subset_with]; exact Imp.refl _ _
  | _, _, .cons h1 h2 => by
    simp only [ext_subset_with]
    exact Imp.and (ext_member_imp (fun u v hu => hq _ _ u v (ev_iff.2 h1) hu) hys)
      (ext_subset_imp hq hys h2)

/-- A value that is the same as a set up to type instantiation is a set of elements that are
the same up to type instantiation. -/
theorem ev_set_left {t : Ty} {xs : List Value} {w : Value} (h : EV (.SetV t xs) w) :
    ∃ u ys, w = .SetV u ys ∧ EVTs xs ys := by
  cases ev_iff.1 h with
  | scalar hs => simp [scalar] at hs
  | set h' _ => exact ⟨_, _, rfl, h'⟩

theorem ev_set_right {u : Ty} {ys : List Value} {v : Value} (h : EV v (.SetV u ys)) :
    ∃ t xs, v = .SetV t xs ∧ EVTs xs ys := by
  generalize hw : Value.SetV u ys = w at h
  cases ev_iff.1 h with
  | scalar hs => subst hw; simp [scalar] at hs
  | set h' _ => cases hw; exact ⟨_, _, rfl, h'⟩
  | _ => cases hw

theorem sim_prop_holds (hO : O.Sound) (hR : RespectsInstances O) {env : Env} {e : Expr}
    {q' : Question} (h : QS (.prop_holds P env e) q') : SimS O polH (.prop_holds P env e) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, S₀, hg₀, hr₀⟩ := h
  have hr := hr₀.restrict_capture e f t1 t2
  have hg := er_restrict hg₀ _ (Scope.keeps_restrict S₀ e f)
  simp only [capture, env_vars] at hr
  intro d qa qa' H
  cases hg
  case forall_ ps qs _ _ h1 h2 =>
    have hp₁ := prs_restrict h1 (S₀.restrict (.Forall ps (.BooleanLiteral true)) (.Forall qs (.BooleanLiteral true)))
      (fun x hx ha hb => ⟨hx.1, by simp [occurs_free, ha], by simp [occurs_free, hb]⟩)
    have hr₁ := hr₀.restrict_capture (.Forall ps (.BooleanLiteral true)) (.Forall qs (.BooleanLiteral true)) t1 t2
    simp only [capture, env_vars] at hr₁
    simp only [Oracle.rhsWith, capture]
    have hi := fun vs fuel => pi_inst_imp (vs := vs) (fuel := fuel) hO hR hP h1 hr h2
      (fun w1 w2 hw => Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hw⟩)
      (fun r r' hrr => vhw_imp H (fun _ _ _ => rfl) hP hrr)
    refine Imp.all3' (fun hd vs fuel r => ?_) (fun hd vs fuel r' => ?_)
    · obtain ⟨r', h⟩ := (hi vs fuel).1 hd r
      exact ⟨r', Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, _, hp₁, hr₁⟩)) h⟩
    · obtain ⟨r, h⟩ := (hi vs fuel).2 hd r'
      exact ⟨r, Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, _, hp₁, hr₁⟩)) h⟩
  case propAnd_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact all_hold_imp H (fun _ _ _ => rfl) hP hr h1
  case propOr_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact some_holds_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) hP hr h1
  case propImplies_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.or (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩)
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
  case propNot_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩
  case propEquals_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.or
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
  case propIf_ h1 h2 h3 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.or
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h3, hr⟩))
  case extEquals_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, a, b, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a', ha', haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨b', hb', hbb⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      exact ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩,
        (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl
          ⟨⟨rfl, hP⟩, haa, hbb⟩).fw hh⟩⟩
    · rintro rfl ⟨fuel, a', b', hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a, ha, haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨b, hb, hbb⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      exact ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩,
        (Hp H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl
          ⟨⟨rfl, hP⟩, haa, hbb⟩).bw hh⟩⟩
  case extElementOfSet_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, a, base, xs, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a', ha', haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨s', hs', hss⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      obtain ⟨base', ys, rfl, hxy⟩ := ev_set_left hss
      exact ⟨fuel, a', base', ys, band_dec'.mpr ⟨⟨ha', hs'⟩,
        (ext_member_imp (fun x y h => Hp H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨⟨rfl, hP⟩, haa, h⟩) hxy).fw hh⟩⟩
    · rintro rfl ⟨fuel, a', base', ys, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a, ha, haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨s, hs, hss⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      obtain ⟨base, xs, rfl, hxy⟩ := ev_set_right hss
      exact ⟨fuel, a, base, xs, band_dec'.mpr ⟨⟨ha, hs⟩,
        (ext_member_imp (fun x y h => Hp H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨⟨rfl, hP⟩, haa, h⟩) hxy).bw hh⟩⟩
  case extSubsetOf_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨s1, hs1, hss1⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨b1', xs', rfl, hxx⟩ := ev_set_left hss1
      obtain ⟨s2, hs2, hss2⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      obtain ⟨b2', ys', rfl, hyy⟩ := ev_set_left hss2
      exact ⟨fuel, b1', xs', b2', ys', band_dec'.mpr ⟨⟨hs1, hs2⟩,
        (ext_subset_imp (fun a b x y ha h => Hp H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨⟨rfl, hP⟩, ha, h⟩) hyy hxx).fw hh⟩⟩
    · rintro rfl ⟨fuel, b1', xs', b2', ys', hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨s1, hs1, hss1⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨b1, xs, rfl, hxx⟩ := ev_set_right hss1
      obtain ⟨s2, hs2, hss2⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      obtain ⟨b2, ys, rfl, hyy⟩ := ev_set_right hss2
      exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
        (ext_subset_imp (fun a b x y ha h => Hp H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨⟨rfl, hP⟩, ha, h⟩) hyy hxx).bw hh⟩⟩
  all_goals exact Imp.of_eq rfl

theorem sim_prop_fails (hO : O.Sound) (hR : RespectsInstances O) {env : Env} {e : Expr}
    {q' : Question} (h : QS (.prop_fails P env e) q') : SimS O polF (.prop_fails P env e) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, S₀, hg₀, hr₀⟩ := h
  have hr := hr₀.restrict_capture e f t1 t2
  have hg := er_restrict hg₀ _ (Scope.keeps_restrict S₀ e f)
  simp only [capture, env_vars] at hr
  intro d qa qa' H
  cases hg
  case forall_ ps qs _ _ h1 h2 =>
    have hp₁ := prs_restrict h1 (S₀.restrict (.Forall ps (.BooleanLiteral true)) (.Forall qs (.BooleanLiteral true)))
      (fun x hx ha hb => ⟨hx.1, by simp [occurs_free, ha], by simp [occurs_free, hb]⟩)
    have hr₁ := hr₀.restrict_capture (.Forall ps (.BooleanLiteral true)) (.Forall qs (.BooleanLiteral true)) t1 t2
    simp only [capture, env_vars] at hr₁
    simp only [Oracle.rhsWith, capture]
    refine Imp.ex (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
      exact Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, values_refl' vs, _, hp₁, hr₁⟩)
        (body_imp (k := fun env b => .fails P env b) h1 hr
          fun w1 w2 hw => Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hw⟩)
  case propAnd_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact some_fails_imp H (fun _ _ _ => rfl) (fun _ _ _ => rfl) hP hr h1
  case propOr_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact all_fail_imp H (fun _ _ _ => rfl) hP hr h1
  case propImplies_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩)
  case propNot_ h1 =>
    simp only [Oracle.rhsWith, capture]
    exact Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩
  case propEquals_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.or
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
  case propIf_ h1 h2 h3 =>
    simp only [Oracle.rhsWith, capture]
    exact Imp.or
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h2, hr⟩))
      (Imp.and (Hp H rfl ⟨⟨rfl, hP⟩, _, h1, hr⟩) (Hp H rfl ⟨⟨rfl, hP⟩, _, h3, hr⟩))
  case extEquals_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, a, b, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a', ha', haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨b', hb', hbb⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      have hn := (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl
        ⟨⟨rfl, hP⟩, haa, hbb⟩).bw
      refine ⟨fuel, a', b', band_dec'.mpr ⟨⟨ha', hb'⟩, ?_⟩⟩
      cases hq : qa' (.ext_equal P a' b')
      · rfl
      · rw [hn hq] at hh; cases hh
    · rintro rfl ⟨fuel, a', b', hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a, ha, haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨b, hb, hbb⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      have hn := (Hn H (r := .ext_equal P a b) (r' := .ext_equal P a' b') rfl
        ⟨⟨rfl, hP⟩, haa, hbb⟩).fw
      refine ⟨fuel, a, b, band_dec'.mpr ⟨⟨ha, hb⟩, ?_⟩⟩
      cases hq : qa (.ext_equal P a b)
      · rfl
      · rw [hn hq] at hh; cases hh
  case extElementOfSet_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, a, base, xs, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a', ha', haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨s', hs', hss⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      obtain ⟨base', ys, rfl, hxy⟩ := ev_set_left hss
      exact ⟨fuel, a', base', ys, band_dec'.mpr ⟨⟨ha', hs'⟩,
        (Imp.not (ext_member_imp (fun x y h => Hn H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨⟨rfl, hP⟩, haa, h⟩) hxy)).fw hh⟩⟩
    · rintro rfl ⟨fuel, a', base', ys, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨a, ha, haa⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨s, hs, hss⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      obtain ⟨base, xs, rfl, hxy⟩ := ev_set_right hss
      exact ⟨fuel, a, base, xs, band_dec'.mpr ⟨⟨ha, hs⟩,
        (Imp.not (ext_member_imp (fun x y h => Hn H (r := .ext_equal P a x) (r' := .ext_equal P a' y) rfl ⟨⟨rfl, hP⟩, haa, h⟩) hxy)).bw hh⟩⟩
  case extSubsetOf_ h1 h2 =>
    simp only [Oracle.rhsWith, capture]
    refine Imp.dec ?_ ?_
    · rintro rfl ⟨fuel, b1, xs, b2, ys, hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨s1, hs1, hss1⟩ := (eval_rr hO hR hP fuel h1 hr).ok hab.1
      obtain ⟨b1', xs', rfl, hxx⟩ := ev_set_left hss1
      obtain ⟨s2, hs2, hss2⟩ := (eval_rr hO hR hP fuel h2 hr).ok hab.2
      obtain ⟨b2', ys', rfl, hyy⟩ := ev_set_left hss2
      exact ⟨fuel, b1', xs', b2', ys', band_dec'.mpr ⟨⟨hs1, hs2⟩,
        (Imp.not (ext_subset_imp (fun a b x y ha h => Hn H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨⟨rfl, hP⟩, ha, h⟩) hyy hxx)).fw hh⟩⟩
    · rintro rfl ⟨fuel, b1', xs', b2', ys', hh⟩
      obtain ⟨hab, hh⟩ := band_dec'.mp hh
      obtain ⟨s1, hs1, hss1⟩ := (eval_rr hO hR hP fuel h1 hr).ok' hab.1
      obtain ⟨b1, xs, rfl, hxx⟩ := ev_set_right hss1
      obtain ⟨s2, hs2, hss2⟩ := (eval_rr hO hR hP fuel h2 hr).ok' hab.2
      obtain ⟨b2, ys, rfl, hyy⟩ := ev_set_right hss2
      exact ⟨fuel, b1, xs, b2, ys, band_dec'.mpr ⟨⟨hs1, hs2⟩,
        (Imp.not (ext_subset_imp (fun a b x y ha h => Hn H (r := .ext_equal P a x) (r' := .ext_equal P b y) rfl ⟨⟨rfl, hP⟩, ha, h⟩) hyy hxx)).bw hh⟩⟩
  all_goals exact Imp.of_eq rfl

end

end Stainless.Instance
