/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types
import Stainless.Respects.Terms
import Stainless.Respects.Functions
import Stainless.Respects.ExtEqual
import Stainless.Respects.Congruent

/-!
# Determination respects equivalence

Two questions are equivalent (`QE`) when they ask the same of equivalent values, at types and
expressions that match, in environments that give equivalent values to the variables that the
match pairs. `SQ` is the equivalence closure of `QE`. Under answers that respect `SQ`, equivalent
questions have the same definitions (`rhs_sq`), so determination with such answers (`O.DetC SQ`)
gives equivalent questions the same answers (`det_respects`). Nothing is assumed of the oracle's
answers on the questions, only that its answers on values (the equality of values, the members of
sets, bags and maps) respect equivalence (`RespectsValues`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

variable {O : Oracle}

theorem sim_assumption_holds {P : Program} {env : Env} {p : Expr} {q' : Question}
    (h : QE (.assumption_holds P env p) q') (qa : Question → Bool) (d : Bool) :
    Imp d (O.rhsWith qa (.assumption_holds P env p)) (O.rhsWith qa q') := by
  cases q' <;> try exact h.elim
  rename_i P' env' p'
  obtain ⟨rfl, hc⟩ := h
  simp only [Oracle.rhsWith]
  refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.symm.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩

theorem sim_assumption_fails {P : Program} {env : Env} {p : Expr} {q' : Question}
    (h : QE (.assumption_fails P env p) q') (qa : Question → Bool) (d : Bool) :
    Imp d (O.rhsWith qa (.assumption_fails P env p)) (O.rhsWith qa q') := by
  cases q' <;> try exact h.elim
  rename_i P' env' p'
  obtain ⟨rfl, hc⟩ := h
  simp only [Oracle.rhsWith]
  refine Imp.of_eq (decide_eq_decide.2 ⟨?_, ?_⟩)
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.symm.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩

theorem Imp.eq_of_both {a b : Bool} (h1 : Imp true a b) (h2 : Imp false a b) : a = b := by
  cases a <;> cases b <;> simp [Imp] at h1 h2 ⊢

theorem Sim.resp_eq {pol : Question → Bool} {q q' : Question} (h : Sim O pol q q')
    {qa : Question → Bool} (hqa : Respecting SQ qa) : O.rhsWith qa q = O.rhsWith qa q' :=
  Imp.eq_of_both (h.resp (fun _ _ hr => qe_eq hqa hr) true)
    (h.resp (fun _ _ hr => qe_eq hqa hr) false)

/-- Under answers that respect `SQ`, equivalent questions have the same definitions. -/
theorem rhs_qe (hO : O.Sound) (hV : RespectsValues O) {q q' : Question} {qa : Question → Bool}
    (hqa : Respecting SQ qa) (h : QE q q') : O.rhsWith qa q = O.rhsWith qa q' := by
  cases q
  case has_type => exact (sim_has_type hO hV h).resp_eq hqa
  case holds => exact (sim_holds hV h).resp_eq hqa
  case invariant_holds => exact (sim_invariant hV h).resp_eq hqa
  case function_has_type => exact (sim_function_has_type hV h).resp_eq hqa
  case pi_has_type => exact (sim_pi_has_type hO hV h).resp_eq hqa
  case function_terminates => exact (sim_function_terminates hV h).resp_eq hqa
  case pi_terminates => exact (sim_pi_terminates hV h).resp_eq hqa
  case congruent P f =>
    cases q' <;> try exact h.elim
    obtain ⟨rfl, hf⟩ := h
    exact rhs_congruent hO hV hqa hf
  case sigma_has_type => exact (sim_sigma h).resp_eq hqa
  case have_types => exact (sim_have_types h).resp_eq hqa
  case params_have_types => exact (sim_params h).resp_eq hqa
  case all_have_type => exact (sim_all_have_type h).resp_eq hqa
  case bag_has_type => exact (sim_bag h).resp_eq hqa
  case map_has_type => exact (sim_map h).resp_eq hqa
  case prop_holds => exact (sim_prop_holds hV h).resp_eq hqa
  case prop_fails => exact (sim_prop_fails hV h).resp_eq hqa
  case fails => exact (sim_fails hV h).resp_eq hqa
  case ext_equal => exact (sim_ext_equal hO hV h).resp_eq hqa
  case assumption_holds =>
    exact Imp.eq_of_both (sim_assumption_holds h qa true) (sim_assumption_holds h qa false)
  case assumption_fails =>
    exact Imp.eq_of_both (sim_assumption_fails h qa true) (sim_assumption_fails h qa false)

/-- Under answers that respect `SQ`, questions linked by `SQ` have the same definitions. -/
theorem rhs_sq (hO : O.Sound) (hV : RespectsValues O) (q q' : Question) (qa : Question → Bool)
    (hq : SQ q q') (hqa : Respecting SQ qa) : O.rhsWith qa q = O.rhsWith qa q' := by
  rcases hq with rfl | hq
  · rfl
  induction hq with
  | step h => exact rhs_qe hO hV hqa h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- What the semantics determines of a question, with answers that respect `SQ`, it determines of
every equivalent one. -/
theorem det_respects (hO : O.Sound) (hV : RespectsValues O) {q q' : Question} {β : Bool}
    (h : O.DetC SQ q β) (hq : QE q q') : O.DetC SQ q' β :=
  Oracle.DetC.inv (rhs_sq hO hV) h (.inr (.step hq))

end Stainless.Equivalent
