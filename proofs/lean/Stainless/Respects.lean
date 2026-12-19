/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types
import Stainless.Respects.Terms
import Stainless.Respects.Functions
import Stainless.Respects.ExtEqual
import Stainless.Respects.Shapes

/-!
# Determination respects equivalence

Two questions are equivalent (`QE`) when they ask the same of equivalent values, at types and
expressions that match, in environments that give equivalent values to the variables that the
match pairs. What the semantics determines of a question, it determines of every equivalent
one: `det_respects`. Nothing is assumed of the oracle's answers on the questions, only that its
answers on values (the equality of values, the members of sets, bags and maps) respect
equivalence: `RespectsValues`.

The definition of each question consults the answers on equivalent questions, some positively
and some negatively, so the proof orders the answers on equivalent questions in a direction and
shows that each definition keeps the order (`Sim`), one lemma per kind of question.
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

theorem sim_all (hO : O.Sound) (hV : RespectsValues O) (q q' : Question) (h : QE q q')
    (ha : isAsm q = false) : ∃ pol, Sim O pol q q' := by
  cases q
  case has_type => exact ⟨_, sim_has_type hO hV h⟩
  case holds => exact ⟨_, sim_holds hV h⟩
  case invariant_holds => exact ⟨_, sim_invariant hV h⟩
  case function_has_type => exact ⟨_, sim_function_has_type hV h⟩
  case pi_has_type => exact ⟨_, sim_pi_has_type hO hV h⟩
  case function_terminates => exact ⟨_, sim_function_terminates hV h⟩
  case pi_terminates => exact ⟨_, sim_pi_terminates hV h⟩
  case sigma_has_type => exact ⟨_, sim_sigma h⟩
  case have_types => exact ⟨_, sim_have_types h⟩
  case params_have_types => exact ⟨_, sim_params h⟩
  case all_have_type => exact ⟨_, sim_all_have_type h⟩
  case bag_has_type => exact ⟨_, sim_bag h⟩
  case map_has_type => exact ⟨_, sim_map h⟩
  case prop_holds => exact ⟨_, sim_prop_holds hV h⟩
  case prop_fails => exact ⟨_, sim_prop_fails hV h⟩
  case fails => exact ⟨_, sim_fails hV h⟩
  case ext_equal => exact ⟨_, sim_ext_equal hO hV h⟩
  case has_shape => exact ⟨_, sim_has_shape hO hV h⟩
  case function_has_shape => exact ⟨_, sim_function_has_shape hV h⟩
  case have_shapes => exact ⟨_, sim_have_shapes h⟩
  case all_have_shape => exact ⟨_, sim_all_have_shape h⟩
  case bag_has_shape => exact ⟨_, sim_bag_shape h⟩
  case map_has_shape => exact ⟨_, sim_map_shape h⟩
  case assumption_holds => exact absurd ha (by simp [isAsm])
  case assumption_fails => exact absurd ha (by simp [isAsm])

/-- What the semantics determines of a question, with answers that answer the assumptions of a
class alike, it determines of every equivalent one. -/
theorem det_respects (hO : O.Sound) (hV : RespectsValues O) {q q' : Question} {β : Bool}
    (h : O.DetC SA q β) (hq : QE q q') : O.DetC SA q' β :=
  det_of_sim (fun q q' qa h _ => rhs_sa q q' qa h) (sim_all hO hV) h q' hq

end Stainless.Equivalent
