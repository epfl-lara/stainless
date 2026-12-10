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
  intro d qa qa' H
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
    · exact imp_value_eq hV ha0 hb0
  case ClosureV ps body cenv =>
    obtain ⟨ctys, vars⟩ := cenv
    rw [EV, eqv_iff] at ha; simp only [Inv] at ha
    obtain ⟨qs, body', vars2, pairs, rfl, hj, hc⟩ := ha
    cases b
    case ClosureV ps2 body2 cenv2 =>
      obtain ⟨ctys2, varsb⟩ := cenv2
      rw [EV, eqv_iff] at hb; simp only [Inv] at hb
      obtain ⟨qs2, body2', varsb2, pairs2, rfl, hj2, hc2⟩ := hb
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases eq <;> simp only [Oracle.rhsWith]
      · exact Imp.refl _ _
      · obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
        refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
          refine Imp.or (Imp.not (Hn H rfl ⟨rfl, rfl, values_refl' vs, [], by
            simp only [env_types]
            rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hO _ hxs]
            exact G.refl_nil (refl_types _ [] Diag.nil fun t _ rho hd => refl_type hd t)⟩))
            (Imp.or ?_ ?_)
        all_goals first
          | (refine Imp.dec ?_ ?_
             · rintro - h fuel x'
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x, hx1, -⟩ := (apply_rr' hV fuel ha0 (values_refl' vs)).ok' hx
                 exact (band_not.mp (h fuel x)).1 hx1
               · obtain ⟨x, hx1, -⟩ := (apply_rr' hV fuel hb0 (values_refl' vs)).ok' hx
                 exact (band_not.mp (h fuel x)).2 hx1
             · rintro - h fuel x
               rw [band_not]
               refine ⟨fun hx => ?_, fun hx => ?_⟩
               · obtain ⟨x', hx1, -⟩ := (apply_rr' hV fuel ha0 (values_refl' vs)).ok hx
                 exact (band_not.mp (h fuel x')).1 hx1
               · obtain ⟨x', hx1, -⟩ := (apply_rr' hV fuel hb0 (values_refl' vs)).ok hx
                 exact (band_not.mp (h fuel x')).2 hx1)
          | (refine Imp.dec ?_ ?_
             · rintro rfl ⟨fuel, x, y, hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x', hx', hxx⟩ := (apply_rr' hV fuel ha0 (values_refl' vs)).ok hxy.1
               obtain ⟨y', hy', hyy⟩ := (apply_rr' hV fuel hb0 (values_refl' vs)).ok hxy.2
               exact ⟨fuel, x', y', band_dec'.mpr ⟨⟨hx', hy'⟩,
                 (Hp H (r := .ext_equal _ x y) (r' := .ext_equal _ x' y') rfl
                   ⟨rfl, hxx, hyy⟩).fw hh⟩⟩
             · rintro rfl ⟨fuel, x', y', hh⟩
               obtain ⟨hxy, hh⟩ := band_dec'.mp hh
               obtain ⟨x, hx, hxx⟩ := (apply_rr' hV fuel ha0 (values_refl' vs)).ok' hxy.1
               obtain ⟨y, hy, hyy⟩ := (apply_rr' hV fuel hb0 (values_refl' vs)).ok' hxy.2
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
    simp only [Oracle.rhsWith]
    cases a' <;> first
      | exact imp_value_eq hV ha0 hb0
      | exact (h1 _ rfl).elim
      | exact (h2 _ _ _ rfl).elim
      | exact (h3 _ _ _ rfl).elim

end

end Stainless.Equivalent
