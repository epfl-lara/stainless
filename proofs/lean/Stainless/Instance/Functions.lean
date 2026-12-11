/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Props

/-!
# The same up to type instantiation: the questions of functions

The definitions of the questions of the type and the termination of a function, and of the
extensional equality of two values, simulate those of the questions that are the same up to type
instantiation.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

open Classical

/-- Statements on all results of a call are ordered where the calls give results that are the
same up to type instantiation. -/
theorem imp_all3 {d : Bool} {p p' : List Value → Int → Value → Prop}
    {b b' : List Value → Int → Value → Bool}
    (fw : ∀ vs fuel r, p vs fuel r → ∃ r', p' vs fuel r' ∧ EV r r')
    (bw : ∀ vs fuel r', p' vs fuel r' → ∃ r, p vs fuel r ∧ EV r r')
    (hb : ∀ vs fuel r r', EV r r' → Imp d (b vs fuel r) (b' vs fuel r')) :
    Imp d (decide (∀ vs fuel r, (!(decide (p vs fuel r)) || b vs fuel r) = true))
      (decide (∀ vs fuel r, (!(decide (p' vs fuel r)) || b' vs fuel r) = true)) := by
  refine Imp.dec ?_ ?_
  · rintro rfl h vs fuel r'
    rw [bor_dec]
    intro hp
    obtain ⟨r, hr, hrr⟩ := bw vs fuel r' hp
    exact (hb vs fuel r r' hrr).fw (bor_dec.mp (h vs fuel r) hr)
  · rintro rfl h vs fuel r
    rw [bor_dec]
    intro hp
    obtain ⟨r', hr, hrr⟩ := fw vs fuel r hp
    exact (hb vs fuel r r' hrr).bw (bor_dec.mp (h vs fuel r') hr)

section
variable {O : Oracle}

theorem imp_returns (hO : O.Sound) (hR : RespectsInstances O) {P : Program} (hP : NoModel P)
    {d : Bool} {f g : Value} (hf : EV f g) (vs : List Value) :
    Imp d (decide (∃ (fuel : Int) (r : Value), decide (apply O P fuel f vs = .Ok r) = true))
      (decide (∃ (fuel : Int) (r : Value), decide (apply O P fuel g vs = .Ok r) = true)) := by
  refine Imp.dec ?_ ?_
  · rintro - ⟨fuel, r, hr⟩
    obtain ⟨r', hr', -⟩ :=
      (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok (of_decide_eq_true hr)
    exact ⟨fuel, r', decide_eq_true hr'⟩
  · rintro - ⟨fuel, r', hr'⟩
    obtain ⟨r, hr, -⟩ :=
      (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok' (of_decide_eq_true hr')
    exact ⟨fuel, r, decide_eq_true hr⟩

theorem sim_function_has_type (hO : O.Sound) (hR : RespectsInstances O) {P : Program}
    {env : Env} {f : Value} {from_ : List Ty} {to : Ty} {q' : Question}
    (h : QS (.function_has_type P env f from_ to) q') :
    SimS O polN (.function_has_type P env f from_ to) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from' to'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hf, S, hfrom, hto, hr⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  refine imp_all3
    (fun vs fuel r hr => (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok hr)
    (fun vs fuel r' hr => (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok' hr)
    (fun vs fuel r r' hrr => ?_)
  exact Imp.and
    (Imp.or
      (Imp.not (Hn H rfl ⟨⟨rfl, hP.shape⟩, values_refl' vs, Scope.none, trs_erase hfrom _,
        VRT.none _ _⟩))
      (Hp H rfl ⟨⟨rfl, hP.shape⟩, hrr, Scope.none, tr_erase hto _, VRT.none _ _⟩))
    (Imp.and
    (Imp.or
      (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, Scope.none, trs_erase hfrom _,
        VRT.none _ _⟩))
      (Hp H rfl ⟨⟨rfl, hP⟩, hrr, Scope.none, tr_erase hto _, VRT.none _ _⟩))
    (Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, S, hfrom, hr⟩))
      (Hp H rfl ⟨⟨rfl, hP⟩, hrr, S, hto, hr⟩)))

theorem sim_function_terminates (hO : O.Sound) (hR : RespectsInstances O) {P : Program}
    {env : Env} {f : Value} {from_ : List Ty} {q' : Question}
    (h : QS (.function_terminates P env f from_) q') :
    SimS O polN (.function_terminates P env f from_) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hf, S, hfrom, hr⟩ := h
  intro d qa qa' H
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases ft <;> simp only [Oracle.rhsWith]
  · exact Imp.refl _ _
  · refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
      exact Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, S, hfrom, hr⟩))
        (imp_returns hO hR hP hf vs)

theorem sim_pi_terminates (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env}
    {f : Value} {ps : List Param} {q' : Question} (h : QS (.pi_terminates P env f ps) q') :
    SimS O polN (.pi_terminates P env f ps) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g qs
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hf, S, hps, hr⟩ := h
  intro d qa qa' H
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases ft <;> simp only [Oracle.rhsWith]
  · exact Imp.refl _ _
  · refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
      exact Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, S, hps, hr⟩))
        (imp_returns hO hR hP hf vs)

theorem sim_pi_has_type (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env}
    {f : Value} {ps : List Param} {to : Ty} {q' : Question}
    (h : QS (.pi_has_type P env f ps to) q') : SimS O polN (.pi_has_type P env f ps to) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g qs to'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hf, S, hps, hto, hr⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith, env_types, env_vars]
  rw [← hps.ids]
  have core : ∀ (vs : List Value) (r r' : Value) (bs : List Binding), EV r r' →
      bind_all (param_ids ps) vs = .Ok bs →
      Imp d
        (((!qa (.have_types (shape_program P) (.Env t1 v1) vs (erase_params ps))) ||
            qa (.has_type (shape_program P) (.Env t1 v1) r (erase to))) &&
          (((!qa (.have_types P (.Env t1 v1) vs (erase_params ps))) ||
            qa (.has_type P (.Env t1 v1) r (erase to))) &&
          ((!qa (.params_have_types P (.Env t1 v1) vs ps)) ||
            qa (.has_type P (.Env t1 (append_env bs v1)) r to))))
        (((!qa' (.have_types (shape_program P) (.Env t2 v2) vs (erase_params qs))) ||
            qa' (.has_type (shape_program P) (.Env t2 v2) r' (erase to'))) &&
          (((!qa' (.have_types P (.Env t2 v2) vs (erase_params qs))) ||
            qa' (.has_type P (.Env t2 v2) r' (erase to'))) &&
          ((!qa' (.params_have_types P (.Env t2 v2) vs qs)) ||
            qa' (.has_type P (.Env t2 (append_env bs v2)) r' to')))) := by
    intro vs r r' bs hrr hb
    exact Imp.and
      (Imp.or
        (Imp.not (Hn H rfl ⟨⟨rfl, hP.shape⟩, values_refl' vs, Scope.none, prs_erase hps _,
          VRT.none _ _⟩))
        (Hp H rfl ⟨⟨rfl, hP.shape⟩, hrr, Scope.none, tr_erase hto _, VRT.none _ _⟩))
      (Imp.and
      (Imp.or
        (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, Scope.none, prs_erase hps _,
          VRT.none _ _⟩))
        (Hp H rfl ⟨⟨rfl, hP⟩, hrr, Scope.none, tr_erase hto _, VRT.none _ _⟩))
      (Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, S, hps, hr⟩))
        (Hp H rfl ⟨⟨rfl, hP⟩, hrr, _, hto, hr.binds _ (EVTs.refl vs) hb hb⟩)))
  refine Imp.dec ?_ ?_
  · rintro rfl hall vs fuel r' bs
    rw [band_dec2]
    intro hb hr'
    obtain ⟨r, hr, hrr⟩ := (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok' hr'
    exact (core vs r r' bs hrr hb).fw (band_dec2.mp (hall vs fuel r bs) hb hr)
  · rintro rfl hall vs fuel r bs
    rw [band_dec2]
    intro hb hr
    obtain ⟨r', hr', hrr⟩ := (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok hr
    exact (core vs r r' bs hrr hb).bw (band_dec2.mp (hall vs fuel r' bs) hb hr')

/-! ## Extensional equality -/

variable {d : Bool} {qa qa' : Question → Bool} {P : Program}

theorem imp_value_eq (hR : RespectsInstances O) {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') :
    Imp d (decide (∃ fuel : Int, decide (O.value_eq P fuel a b = .Ok true) = true))
      (decide (∃ fuel : Int, decide (O.value_eq P fuel a' b' = .Ok true) = true)) :=
  Imp.dec (fun _ ⟨f, hf⟩ => ⟨f, by rw [← value_eq_eq hR ha hb]; exact hf⟩)
    (fun _ ⟨f, hf⟩ => ⟨f, by rw [value_eq_eq hR ha hb]; exact hf⟩)

theorem all_ext_imp (H : ∀ r r', QS r r' → Imp (d == polN r) (qa r) (qa' r')) (hP : NoModel P) :
    ∀ (xs xs' ys ys' : List Value), EVs xs xs' → EVs ys ys' →
    Imp d (all_ext_equal_with O qa P xs ys) (all_ext_equal_with O qa' P xs' ys')
  | [], [], [], [], _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | [], [], _ :: _, _ :: _, _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | _ :: _, _ :: _, [], [], _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | x :: xs, x' :: xs', y :: ys, y' :: ys', hx, hy => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx hy
    simp only [all_ext_equal_with]
    exact Imp.and
      (Hp H (r := .ext_equal P x y) (r' := .ext_equal P x' y') rfl ⟨⟨rfl, hP⟩, hx.1, hy.1⟩)
      (all_ext_imp H hP xs xs' ys ys' hx.2 hy.2)
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | _, _, [], _ :: _, _, h => by simp [EVs] at h
  | _, _, _ :: _, [], _, h => by simp [EVs] at h

theorem not_tuple {b b' : Value} (h : EV b b') (hn : ∀ ys, b ≠ .TupleV ys) :
    ∀ ys, b' ≠ .TupleV ys := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem not_adt {b b' : Value} (h : EV b b') (hn : ∀ c tps ys, b ≠ .ADTV c tps ys) :
    ∀ c tps ys, b' ≠ .ADTV c tps ys := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem not_closure {b b' : Value} (h : EV b b') (hn : ∀ ps e env, b ≠ .ClosureV ps e env) :
    ∀ ps e env, b' ≠ .ClosureV ps e env := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem ev_tuple_inv {xs : List Value} {a' : Value} (h : EV (.TupleV xs) a') :
    ∃ xs', a' = .TupleV xs' ∧ EVs xs xs' := by
  cases ev_iff.1 h with
  | scalar hs => simp [scalar] at hs
  | tuple h' => exact ⟨_, rfl, evs_iff.2 h'⟩

theorem ev_adt_inv {c : Id} {tps : List Ty} {xs : List Value} {a' : Value}
    (h : EV (.ADTV c tps xs) a') : ∃ xs', a' = .ADTV c tps xs' ∧ EVs xs xs' := by
  cases ev_iff.1 h with
  | scalar hs => simp [scalar] at hs
  | adt h' => exact ⟨_, rfl, evs_iff.2 h'⟩

theorem ev_closure_inv {ps : List Param} {body : Expr} {tys₁ : List TypeBinding}
    {vars₁ : List Binding} {a' : Value} (h : EV (.ClosureV ps body (.Env tys₁ vars₁)) a') :
    ∃ S qs c tys₂ vars₂, a' = .ClosureV qs c (.Env tys₂ vars₂) ∧ PRs S tys₁ ps tys₂ qs := by
  cases ev_iff.1 h with
  | scalar hs => simp [scalar] at hs
  | closure h1 _ _ => exact ⟨_, _, _, _, _, rfl, h1⟩

theorem sim_ext_equal (hO : O.Sound) (hR : RespectsInstances O) {a b : Value} {q' : Question}
    (h : QS (.ext_equal P a b) q') : SimS O polN (.ext_equal P a b) q' := by
  cases q' <;> try exact h.elim
  rename_i P' a' b'
  obtain ⟨⟨rfl, hP⟩, ha, hb⟩ := h
  intro d qa qa' H
  have ha0 := ha
  have hb0 := hb
  cases a
  case TupleV xs =>
    obtain ⟨xs', rfl, hxs⟩ := ev_tuple_inv ha
    cases b
    case TupleV ys =>
      obtain ⟨ys', rfl, hys⟩ := ev_tuple_inv hb
      simp only [Oracle.rhsWith]
      exact all_ext_imp H hP _ _ _ _ hxs hys
    all_goals
      have hn := not_tuple hb0 (by intro ys; simp)
      simp only [Oracle.rhsWith]
      cases b' <;> first | exact Imp.refl _ _ | exact (hn _ rfl).elim
  case ADTV c tps xs =>
    obtain ⟨xs', rfl, hxs⟩ := ev_adt_inv ha
    simp only [Oracle.rhsWith]
    cases sort_equality P c <;> simp only []
    · cases b
      case ADTV c2 tps2 ys =>
        obtain ⟨ys', rfl, hys⟩ := ev_adt_inv hb
        exact Imp.and (Imp.refl _ _) (all_ext_imp H hP _ _ _ _ hxs hys)
      all_goals
        have hn := not_adt hb0 (by intro c tps ys; simp)
        cases b' <;> first | exact Imp.refl _ _ | exact (hn _ _ _ rfl).elim
    · exact imp_value_eq hR ha0 hb0
  case ClosureV ps body cenv =>
    obtain ⟨ctys, vars⟩ := cenv
    obtain ⟨S, qs, body', ctys', vars', rfl, hps⟩ := ev_closure_inv ha
    cases b
    case ClosureV ps2 body2 cenv2 =>
      obtain ⟨ctys2, varsb⟩ := cenv2
      obtain ⟨S2, qs2, body2', ctys2', varsb', rfl, -⟩ := ev_closure_inv hb
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases eq <;> simp only [Oracle.rhsWith]
      · exact Imp.refl _ _
      · refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
          refine Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, Scope.all, (by
            simp only [env_types]
            rw [resolve_param_types hO, resolve_param_types hO, prs_resolve hO hps]
            exact trs_refl (ter_refl []) _ fun _ => trivial), VRT.nil _⟩)) (Imp.or ?_ ?_)
        all_goals first
          | (refine Imp.dec ?_ ?_
             · rintro - h fuel x'
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x, hx1, -⟩ := (apply_rr' hO hR hP fuel ha0 (values_refl' vs)).ok' hx
                 exact (band_not.mp (h fuel x)).1 hx1
               · obtain ⟨x, hx1, -⟩ := (apply_rr' hO hR hP fuel hb0 (values_refl' vs)).ok' hx
                 exact (band_not.mp (h fuel x)).2 hx1
             · rintro - h fuel x
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x', hx1, -⟩ := (apply_rr' hO hR hP fuel ha0 (values_refl' vs)).ok hx
                 exact (band_not.mp (h fuel x')).1 hx1
               · obtain ⟨x', hx1, -⟩ := (apply_rr' hO hR hP fuel hb0 (values_refl' vs)).ok hx
                 exact (band_not.mp (h fuel x')).2 hx1)
          | (refine Imp.dec ?_ ?_
             · rintro rfl ⟨fuel, x, y, hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x', hx', hxx⟩ :=
                 (apply_rr' hO hR hP fuel ha0 (values_refl' vs)).ok hxy.1
               obtain ⟨y', hy', hyy⟩ :=
                 (apply_rr' hO hR hP fuel hb0 (values_refl' vs)).ok hxy.2
               exact ⟨fuel, x', y', band_dec'.mpr ⟨⟨hx', hy'⟩,
                 (Hp H (r := .ext_equal _ x y) (r' := .ext_equal _ x' y') rfl
                   ⟨⟨rfl, hP⟩, hxx, hyy⟩).fw hh⟩⟩
             · rintro rfl ⟨fuel, x', y', hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x, hx, hxx⟩ :=
                 (apply_rr' hO hR hP fuel ha0 (values_refl' vs)).ok' hxy.1
               obtain ⟨y, hy, hyy⟩ :=
                 (apply_rr' hO hR hP fuel hb0 (values_refl' vs)).ok' hxy.2
               exact ⟨fuel, x, y, band_dec'.mpr ⟨⟨hx, hy⟩,
                 (Hp H (r := .ext_equal _ x y) (r' := .ext_equal _ x' y') rfl
                   ⟨⟨rfl, hP⟩, hxx, hyy⟩).bw hh⟩⟩)
    all_goals
      have hn := not_closure hb0 (by intro ps e env; simp)
      simp only [Oracle.rhsWith]
      cases b' <;> first | exact Imp.refl _ _ | exact (hn _ _ _ rfl).elim
  all_goals
    have h1 := not_tuple ha0 (by intro ys; simp)
    have h2 := not_adt ha0 (by intro c tps ys; simp)
    have h3 := not_closure ha0 (by intro ps e env; simp)
    simp only [Oracle.rhsWith]
    cases a' <;> first
      | exact imp_value_eq hR ha0 hb0
      | exact (h1 _ rfl).elim
      | exact (h2 _ _ _ rfl).elim
      | exact (h3 _ _ _ rfl).elim

end

end Stainless.Instance
