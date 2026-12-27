/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Functions

/-!
# Simulation: extensional equality

The definition of `ext-equal` simulates that of an equivalent question, by the shapes of the two
values.
-/

namespace Stainless.Equivalent
open Stainless.Semantics
open Classical

section
variable {O : Oracle} {d : Bool} {qa qa' : Question → Bool} {P : Program}

theorem imp_value_eq (hV : RespectsValues O) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    Imp d (decide (∃ fuel : Int, decide (O.value_eq P fuel a b = .Ok true) = true))
      (decide (∃ fuel : Int, decide (O.value_eq P fuel a' b' = .Ok true) = true)) := by
  have e : ∀ fuel, O.value_eq P fuel a b = O.value_eq P fuel a' b' := fun fuel => by
    have := hV.value_eq P fuel a b a' b'
    simpa [respects_value_eq, show equiv_value a a' = true from ha,
      show equiv_value b b' = true from hb] using this
  exact Imp.dec (fun _ ⟨f, hf⟩ => ⟨f, by rw [← e f]; exact hf⟩)
    (fun _ ⟨f, hf⟩ => ⟨f, by rw [e f]; exact hf⟩)

theorem all_ext_imp (H : ∀ r r', QE r r' → Imp (d == polN r) (qa r) (qa' r')) :
    ∀ (xs xs' ys ys' : List Value), EVs xs xs' → EVs ys ys' →
    Imp d (all_ext_equal_with O qa P xs ys) (all_ext_equal_with O qa' P xs' ys')
  | [], [], [], [], _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | [], [], _ :: _, _ :: _, _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | _ :: _, _ :: _, [], [], _, _ => by simp only [all_ext_equal_with]; exact Imp.refl _ _
  | x :: xs, x' :: xs', y :: ys, y' :: ys', hx, hy => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx hy
    simp only [all_ext_equal_with]
    exact Imp.and (Hp H (r := .ext_equal P x y) (r' := .ext_equal P x' y') rfl ⟨rfl, hx.1, hy.1⟩)
      (all_ext_imp H xs xs' ys ys' hx.2 hy.2)
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | _, _, [], _ :: _, _, h => by simp [EVs] at h
  | _, _, _ :: _, [], _, h => by simp [EVs] at h

theorem member_imp (H : ∀ r r', QE r r' → Imp (d == polN r) (qa r) (qa' r')) {x x' : Value}
    (hx : EV x x') : ∀ (ys ys' : List Value), EVs ys ys' →
    Imp d (ext_member_with O qa P ys x) (ext_member_with O qa' P ys' x')
  | [], [], _ => by simp only [ext_member_with]; exact Imp.refl _ _
  | y :: ys, y' :: ys', hy => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hy
    simp only [ext_member_with]
    exact Imp.or (Hp H (r := .ext_equal P x y) (r' := .ext_equal P x' y') rfl ⟨rfl, hx, hy.1⟩)
      (member_imp H hx ys ys' hy.2)
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h

theorem subset_imp (H : ∀ r r', QE r r' → Imp (d == polN r) (qa r) (qa' r')) {ys ys' : List Value}
    (hy : EVs ys ys') : ∀ (xs xs' : List Value), EVs xs xs' →
    Imp d (ext_subset_with O qa P xs ys) (ext_subset_with O qa' P xs' ys')
  | [], [], _ => by simp only [ext_subset_with]; exact Imp.refl _ _
  | x :: xs, x' :: xs', hx => by
    simp only [EVs, values_cons, Bool.and_eq_true] at hx
    simp only [ext_subset_with]
    exact Imp.and (member_imp H hx.1 ys ys' hy) (subset_imp H hy xs xs' hx.2)
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h

theorem not_set {b b' : Value} (h : EV b b') (hn : ∀ u ys, b ≠ .SetV u ys) :
    ∀ u ys, b' ≠ .SetV u ys := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem not_tuple {b b' : Value} (h : EV b b') (hn : ∀ ys, b ≠ .TupleV ys) :
    ∀ ys, b' ≠ .TupleV ys := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem not_adt {b b' : Value} (h : EV b b') (hn : ∀ c tps ys, b ≠ .ADTV c tps ys) :
    ∀ c tps ys, b' ≠ .ADTV c tps ys := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem not_closure {b b' : Value} (h : EV b b') (hn : ∀ ps e env, b ≠ .ClosureV ps e env) :
    ∀ ps e env, b' ≠ .ClosureV ps e env := by
  revert hn; apply eqv_elim _ _ h <;> intros <;> simp_all

theorem band_not {p q : Prop} : (!(decide p) && !(decide q)) = true ↔ ¬ p ∧ ¬ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem sim_ext_equal (hO : O.Sound) (hV : RespectsValues O) {P : Program} {a b : Value} {q' : Question}
    (h : QE (.ext_equal P a b) q') : Sim O polN (.ext_equal P a b) q' := by
  cases q' <;> try exact h.elim
  rename_i P' a' b'
  obtain ⟨rfl, ha, hb⟩ := h
  intro d qa qa' HG H
  have ha0 := ha
  have hb0 := hb
  cases a
  case TupleV xs =>
    rw [EV, eqv_iff] at ha; simp only [Inv] at ha
    obtain ⟨xs', rfl, hxs⟩ := ha
    cases b
    case TupleV ys =>
      rw [EV, eqv_iff] at hb; simp only [Inv] at hb
      obtain ⟨ys', rfl, hys⟩ := hb
      simp only [Oracle.rhsWith]
      exact all_ext_imp H _ _ _ _ hxs hys
    all_goals
      have hn := not_tuple hb0 (by intro ys; simp)
      simp only [Oracle.rhsWith]
      cases b' <;> first | exact Imp.refl _ _ | exact (hn _ rfl).elim
  case SetV t xs =>
    rw [EV, eqv_iff] at ha; simp only [Inv] at ha
    obtain ⟨t', xs', rfl, -, hxs⟩ := ha
    cases b
    case SetV u ys =>
      rw [EV, eqv_iff] at hb; simp only [Inv] at hb
      obtain ⟨u', ys', rfl, -, hys⟩ := hb
      simp only [Oracle.rhsWith]
      exact Imp.and (subset_imp H hys _ _ hxs) (subset_imp H hxs _ _ hys)
    all_goals
      have hn := not_set hb0 (by intro u ys; simp)
      simp only [Oracle.rhsWith]
      cases b' <;> first | exact Imp.refl _ _ | exact (hn _ _ rfl).elim
  case ADTV c tps xs =>
    rw [EV, eqv_iff] at ha; simp only [Inv] at ha
    obtain ⟨xs', rfl, hxs⟩ := ha
    simp only [Oracle.rhsWith]
    cases sort_equality P c <;> simp only []
    · cases b
      case ADTV c2 tps2 ys =>
        rw [EV, eqv_iff] at hb; simp only [Inv] at hb
        obtain ⟨ys', rfl, hys⟩ := hb
        exact Imp.and (Imp.refl _ _) (all_ext_imp H _ _ _ _ hxs hys)
      all_goals
        have hn := not_adt hb0 (by intro c tps ys; simp)
        cases b' <;> first | exact Imp.refl _ _ | exact (hn _ _ _ rfl).elim
    · rename_i f
      refine Imp.or (imp_value_eq hV ha0 hb0) ?_
      rcases xs with _ | ⟨x, _ | ⟨x2, r⟩⟩ <;> rcases xs' with _ | ⟨x', _ | ⟨x2', r'⟩⟩ <;>
        (try (change equiv_values _ _ = true at hxs; simp [values_cons] at hxs; done)) <;>
        (try exact Imp.refl _ _)
      change equiv_values _ _ = true at hxs
      simp only [values_cons, Bool.and_eq_true] at hxs
      apply eqv_elim _ _ hb0
      case scalar =>
        intro v hsc; cases v <;> simp [scalar] at hsc <;> exact Imp.refl _ _
      case adt =>
        intro d tps' ys ys' hys
        rcases ys with _ | ⟨y, _ | ⟨y2, r⟩⟩ <;> rcases ys' with _ | ⟨y', _ | ⟨y2', r'⟩⟩ <;>
          (try (change equiv_values _ _ = true at hys; simp [values_cons] at hys; done)) <;>
          (try exact Imp.refl _ _)
        change equiv_values _ _ = true at hys
        simp only [values_cons, Bool.and_eq_true] at hys
        have hargs : EVs [x, y] [x', y'] := by
          change equiv_values _ _ = true
          simp only [values_cons, values_nil, hxs.1, hys.1, Bool.and_self]
        obtain ⟨ps, ht, -⟩ := refl_types tps [] Diag.nil fun t _ rho hd => refl_type (TEq.self []) hd t
        have hce : ∀ (fuel : Int) (vs : List Value),
            call O P false fuel f tps [] vs =
            call (O.withAnswers (classAns (fun _ => false))) P false fuel f tps [] vs :=
          fun fuel vs => by
            rw [← call_with_answer', call_withAnswers_eq]
            exact call_with_congr' (fun h => Bool.noConfusion h) fuel f tps [] vs
        have hrr_call : ∀ (fuel : Int),
            RR EV (call O P false fuel f tps [] [x, y]) (call O P false fuel f tps [] [x', y']) :=
          fun fuel => by
            rw [hce fuel [x, y], hce fuel [x', y']]
            exact (eqr_iff _ _).1 (call_respects' (P := P) (gd := false)
              (classAns_respects hV (fun _ => false)) fuel f ht hargs)
        refine Imp.dec ?_ ?_
        · rintro rfl ⟨fuel, t, cenv, hh⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          obtain ⟨r', hcall, hrr⟩ := (hrr_call fuel).ok hh.1
          cases cenv
          have hi := (eqv_iff _ _).1 hrr
          obtain ⟨u, tb, vb, _, rfl, hp, hc⟩ := hi
          exact ⟨fuel, u, _, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hcall, (Hp H (r := .prop_holds P (.Env _ _) t) (r' := .prop_holds P (.Env tb vb) u) rfl ⟨rfl, ge_of_prop hp hc⟩).fw hh.2⟩⟩
        · rintro rfl ⟨fuel, t', cenv', hh⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
          obtain ⟨r, hcall, hrr⟩ := (hrr_call fuel).ok_r hh.1
          cases cenv'
          obtain ⟨t, ta, vars, _, rfl, -, -⟩ := (eqv_iff _ _).1 (eqv_symm hrr)
          obtain ⟨_, _, _, _, he, hp, hc⟩ := (eqv_iff _ _).1 hrr
          cases he
          exact ⟨fuel, t, _, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hcall, (Hp H (r := .prop_holds P (.Env ta vars) t) (r' := .prop_holds P (.Env _ _) t') rfl ⟨rfl, ge_of_prop hp hc⟩).bw hh.2⟩⟩
      all_goals (intros; exact Imp.refl _ _)
  case ClosureV ps body cenv =>
    obtain ⟨ctys, vars⟩ := cenv
    rw [EV, eqv_iff] at ha; simp only [Inv] at ha
    obtain ⟨qs, body', ctysa', vars2, pairs, rfl, hj, hc⟩ := ha
    cases b
    case ClosureV ps2 body2 cenv2 =>
      obtain ⟨ctys2, varsb⟩ := cenv2
      rw [EV, eqv_iff] at hb; simp only [Inv] at hb
      obtain ⟨qs2, body2', ctysb', varsb2, pairs2, rfl, hj2, hc2⟩ := hb
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases eq <;> simp only [Oracle.rhsWith]
      · exact Imp.refl _ _
      · obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
        refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
          refine Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, [], by
            simp only [env_types]
            rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs]
            exact G.refl_nil (refl_types _ [] Diag.nil fun t _ rho hd => refl_type (TEq.self []) hd t)⟩))
            (Imp.or ?_ ?_)
        all_goals first
          | (refine Imp.dec ?_ ?_
             · rintro - h fuel x'
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x, hx1, -⟩ := apply_bw hV HG.bw fuel ha0 (values_refl' vs) hx
                 exact (band_not.mp (h fuel x)).1 hx1
               · obtain ⟨x, hx1, -⟩ := apply_bw hV HG.bw fuel hb0 (values_refl' vs) hx
                 exact (band_not.mp (h fuel x)).2 hx1
             · rintro - h fuel x
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x', hx1, -⟩ := apply_fw hV HG.fw fuel ha0 (values_refl' vs) hx
                 exact (band_not.mp (h fuel x')).1 hx1
               · obtain ⟨x', hx1, -⟩ := apply_fw hV HG.fw fuel hb0 (values_refl' vs) hx
                 exact (band_not.mp (h fuel x')).2 hx1)
          | (refine Imp.dec ?_ ?_
             · rintro rfl ⟨fuel, x, y, hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x', hx', hxx⟩ := apply_fw hV HG.fw fuel ha0 (values_refl' vs) hxy.1
               obtain ⟨y', hy', hyy⟩ := apply_fw hV HG.fw fuel hb0 (values_refl' vs) hxy.2
               exact ⟨fuel, x', y', band_dec'.mpr ⟨⟨hx', hy'⟩,
                 (Hp H (r := .ext_equal _ x y) (r' := .ext_equal _ x' y') rfl
                   ⟨rfl, hxx, hyy⟩).fw hh⟩⟩
             · rintro rfl ⟨fuel, x', y', hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x, hx, hxx⟩ := apply_bw hV HG.bw fuel ha0 (values_refl' vs) hxy.1
               obtain ⟨y, hy, hyy⟩ := apply_bw hV HG.bw fuel hb0 (values_refl' vs) hxy.2
               exact ⟨fuel, x, y, band_dec'.mpr ⟨⟨hx, hy⟩,
                 (Hp H (r := .ext_equal _ x y) (r' := .ext_equal _ x' y') rfl
                   ⟨rfl, hxx, hyy⟩).bw hh⟩⟩)
    all_goals
      have hn := not_closure hb0 (by intro ps e env; simp)
      simp only [Oracle.rhsWith]
      cases b' <;> first | exact Imp.refl _ _ | exact (hn _ _ _ rfl).elim
  all_goals
    have h1 := not_tuple ha0 (by intro ys; simp)
    have h2 := not_adt ha0 (by intro c tps ys; simp)
    have h3 := not_closure ha0 (by intro ps e env; simp)
    have h4 := not_set ha0 (by intro u ys; simp)
    simp only [Oracle.rhsWith]
    cases a' <;> first
      | exact imp_value_eq hV ha0 hb0
      | exact (h1 _ rfl).elim
      | exact (h2 _ _ _ rfl).elim
      | exact (h3 _ _ _ rfl).elim
      | exact (h4 _ _ rfl).elim

end

end Stainless.Equivalent
