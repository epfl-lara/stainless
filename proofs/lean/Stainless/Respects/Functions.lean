/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types

/-!
# Simulation: function and Pi types

The definitions of the typing and the termination of a closure at a function type or a Pi type
simulate those of equivalent questions. They consult the typing of the arguments negatively.
-/

namespace Stainless.Equivalent
open Stainless.Semantics
open Classical

/-- The questions that the typing of a function consults positively. -/
def polN : Question → Bool
  | .have_types .. => false
  | .have_shapes .. => false
  | .params_have_types .. => false
  | _ => true

theorem bor_dec {p : Prop} {b : Bool} : (!(decide p) || b) = true ↔ (p → b = true) := by
  by_cases hp : p <;> simp [hp]

/-- Statements on all results of a call are ordered where the calls give equivalent results. -/
theorem Imp.all3 {d : Bool} {p p' : List Value → Int → Value → Prop}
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

theorem imp_returns (hV : RespectsValues O) {P : Program} {d : Bool} {qa qa' : Question → Bool}
    (HG : GuardEq qa qa') {f g : Value} (hf : EV f g) (vs : List Value) :
    Imp d (decide (∃ (fuel : Int) (r : Value),
        decide (apply_with O qa P true fuel f vs = .Ok r) = true))
      (decide (∃ (fuel : Int) (r : Value),
        decide (apply_with O qa' P true fuel g vs = .Ok r) = true)) := by
  refine Imp.dec ?_ ?_
  · rintro - ⟨fuel, r, hr⟩
    obtain ⟨r', hr', -⟩ := apply_fw hV HG.fw fuel hf (values_refl' vs) (of_decide_eq_true hr)
    exact ⟨fuel, r', decide_eq_true hr'⟩
  · rintro - ⟨fuel, r', hr'⟩
    obtain ⟨r, hr, -⟩ := apply_bw hV HG.bw fuel hf (values_refl' vs) (of_decide_eq_true hr')
    exact ⟨fuel, r, decide_eq_true hr⟩

theorem sim_function_has_type (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {from_ : List Ty} {to : Ty} {q' : Question}
    (h : QE (.function_has_type P env f from_ to) q') :
    Sim O polN (.function_has_type P env f from_ to) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from' to'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, hf, hfrom, hto⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith]
  obtain ⟨r1, xs, hxs, hrx⟩ := hfrom
  obtain ⟨r2, ys, hys, hry⟩ := hto
  refine Imp.all3
    (fun vs fuel r hr => apply_fw hV HG.fw fuel hf (values_refl' vs) hr)
    (fun vs fuel r' hr => apply_bw hV HG.bw fuel hf (values_refl' vs) hr)
    (fun vs fuel r r' hrr => ?_)
  have e1 := resolve_all_eq' hV hxs
  have e2 := resolve_type_eq hV hys
  simp only [env_types, env_vars] at e1 e2 ⊢
  rw [e1, e2]
  exact Imp.and
    (Imp.or
      (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, [], [], closedN_erase_all _ _⟩))
      (Hp H rfl ⟨rfl, hrr, [], [], closedN_erase _ _⟩))
    (Imp.and
    (Imp.or
      (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, [], G.closed (closedN_erase_all _ _)⟩))
      (Hp H rfl ⟨rfl, hrr, [], G.closed (closedN_erase _ _)⟩))
    (Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, r1, xs, hxs, hrx⟩))
      (Hp H rfl ⟨rfl, hrr, r2, ys, hys, hry⟩)))

theorem sim_function_terminates (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {from_ : List Ty} {q' : Question} (h : QE (.function_terminates P env f from_) q') :
    Sim O polN (.function_terminates P env f from_) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, hf, hfrom⟩ := h
  intro d qa qa' HG H
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases ft <;> simp only [Oracle.rhsWith]
  · exact Imp.refl _ _
  · refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
      exact Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, hfrom⟩)) (imp_returns hV HG hf vs)

theorem sim_pi_terminates (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {ps : List Param} {q' : Question} (h : QE (.pi_terminates P env f ps) q') :
    Sim O polN (.pi_terminates P env f ps) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g qs
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, hf, hps⟩ := h
  intro d qa qa' HG H
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  cases ft <;> simp only [Oracle.rhsWith]
  · exact Imp.refl _ _
  · refine Imp.all (fun vs => ⟨vs, ?_⟩) (fun vs => ⟨vs, ?_⟩) <;>
      exact Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, hps⟩)) (imp_returns hV HG hf vs)

theorem band_dec2 {p q : Prop} {b : Bool} :
    (!(decide p && decide q) || b) = true ↔ (p → q → b = true) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem sim_pi_has_type (hO : O.Sound) (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {ps : List Param} {to : Ty} {q' : Question} (h : QE (.pi_has_type P env f ps to) q') :
    Sim O polN (.pi_has_type P env f ps to) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g qs to'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, hf, rho, hg⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith, env_types, env_vars]
  have hg' := G.join_iff.mp hg
  obtain ⟨xs, hxs, hrx⟩ := hg'.1
  obtain ⟨ys, hys, hry⟩ := hg'.2
  have hl := params_length hxs
  have e1 := resolve_params_eq hV hO hxs
  have e2 := resolve_type_eq hV hys
  have core : ∀ (vs : List Value) (r r' : Value) (bs bs' : List Binding), EV r r' →
      bind_all (param_ids ps) vs = .Ok bs → bind_all (param_ids qs) vs = .Ok bs' →
      Imp d
        (((!qa (.have_shapes P (.Env [] v1) vs (erase_params (O.resolve_params tys ps)))) ||
            qa (.has_shape P (.Env [] v1) r (erase (O.resolve tys to)))) &&
          (((!qa (.have_types P (.Env [] v1) vs (erase_params (O.resolve_params tys ps)))) ||
            qa (.has_type P (.Env [] v1) r (erase (O.resolve tys to)))) &&
          ((!qa (.params_have_types P (.Env tys v1) vs ps)) ||
            qa (.has_type P (.Env tys (append_env bs v1)) r to))))
        (((!qa' (.have_shapes P (.Env [] v2) vs (erase_params (O.resolve_params tys' qs)))) ||
            qa' (.has_shape P (.Env [] v2) r' (erase (O.resolve tys' to')))) &&
          (((!qa' (.have_types P (.Env [] v2) vs (erase_params (O.resolve_params tys' qs)))) ||
            qa' (.has_type P (.Env [] v2) r' (erase (O.resolve tys' to')))) &&
          ((!qa' (.params_have_types P (.Env tys' v2) vs qs)) ||
            qa' (.has_type P (.Env tys' (append_env bs' v2)) r' to')))) := by
    intro vs r r' bs bs' hrr hb1 hb2
    rw [e1, e2]
    exact Imp.and
      (Imp.or
        (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, [], [], closedN_erase_params _ _⟩))
        (Hp H rfl ⟨rfl, hrr, [], [], closedN_erase _ _⟩))
      (Imp.and
      (Imp.or
        (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, [], G.closed (closedN_erase_params _ _)⟩))
        (Hp H rfl ⟨rfl, hrr, [], G.closed (closedN_erase _ _)⟩))
      (Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, rho, hg'.1⟩))
        (Hp H rfl ⟨rfl, hrr, _, ys, hys,
          hry.binds ps qs vs vs bs bs' hb1 hb2 (values_refl' vs)⟩)))
  have binds : ∀ vs, (∃ bs, bind_all (param_ids ps) vs = .Ok bs) ↔
      (∃ bs', bind_all (param_ids qs) vs = .Ok bs') := by
    intro vs
    rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl1⟩ | ⟨hb1, hl1⟩ <;>
      rcases bind_cases (param_ids qs) vs with ⟨bs', hb2, hl2⟩ | ⟨hb2, hl2⟩
    · exact ⟨fun _ => ⟨bs', hb2⟩, fun _ => ⟨bs, hb1⟩⟩
    · exact (hl2 (by omega)).elim
    · exact (hl1 (by omega)).elim
    · simp [hb1, hb2]
  refine Imp.dec ?_ ?_
  · rintro rfl hall vs fuel r' bs'
    rw [band_dec2]
    intro hb2 hr'
    obtain ⟨bs, hb1⟩ := (binds vs).mpr ⟨bs', hb2⟩
    obtain ⟨r, hr, hrr⟩ := apply_bw hV HG.bw fuel hf (values_refl' vs) hr'
    exact (core vs r r' bs bs' hrr hb1 hb2).fw (band_dec2.mp (hall vs fuel r bs) hb1 hr)
  · rintro rfl hall vs fuel r bs
    rw [band_dec2]
    intro hb1 hr
    obtain ⟨bs', hb2⟩ := (binds vs).mp ⟨bs, hb1⟩
    obtain ⟨r', hr', hrr⟩ := apply_fw hV HG.fw fuel hf (values_refl' vs) hr
    exact (core vs r r' bs bs' hrr hb1 hb2).bw (band_dec2.mp (hall vs fuel r' bs') hb2 hr')

end

end Stainless.Equivalent
