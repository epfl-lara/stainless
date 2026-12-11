/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Functions
import Stainless.Instance.Shapes

/-!
# Determination respects type instantiation

Two questions are the same up to type instantiation (`QS`) when they ask the same of values that
are, at types and expressions that are, in environments that give such values to the variables
in scope. Two types are the same up to type instantiation when unfolding the type parameters
that their type environments bind makes them the same. What the semantics determines of a
question, it determines of every such question: `det_instance`. So a value has a type under a
type parameter exactly when it has the type that the type parameter stands for.

The oracle's answers on values (the equality of values, the members of sets, bags and maps) are
assumed to respect the relation (`RespectsInstances`), and the program to have no model of its
uninterpreted functions (`NoModel`), which the semantics looks up at types that it doesn't
erase.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

variable {O : Oracle}

/-- The definitions of two questions that are the same up to type instantiation take the
steps. -/
theorem steps_all (hO : O.Sound) (hR : RespectsInstances O) (q q' : Question) (h : QS q q') :
    Steps O q q' := by
  cases q
  case has_type => exact steps_has_type hO hR h
  case holds => exact .inl ⟨_, sim_holds hO hR h⟩
  case invariant_holds => exact .inl ⟨_, sim_invariant hO hR h⟩
  case function_has_type => exact .inl ⟨_, sim_function_has_type hO hR h⟩
  case pi_has_type => exact .inl ⟨_, sim_pi_has_type hO hR h⟩
  case function_terminates => exact .inl ⟨_, sim_function_terminates hO hR h⟩
  case pi_terminates => exact .inl ⟨_, sim_pi_terminates hO hR h⟩
  case sigma_has_type => exact .inl ⟨_, sim_sigma h⟩
  case have_types => exact .inl ⟨_, sim_have_types h⟩
  case params_have_types => exact .inl ⟨_, sim_params h⟩
  case all_have_type => exact .inl ⟨_, sim_all_have_type h⟩
  case bag_has_type => exact .inl ⟨_, sim_bag h⟩
  case map_has_type => exact .inl ⟨_, sim_map h⟩
  case prop_holds => exact .inl ⟨_, sim_prop_holds hO hR h⟩
  case prop_fails => exact .inl ⟨_, sim_prop_fails hO hR h⟩
  case fails => exact .inl ⟨_, sim_fails hO hR h⟩
  case ext_equal => exact .inl ⟨_, sim_ext_equal hO hR h⟩
  case has_shape => exact steps_has_shape hO hR h
  case function_has_shape => exact .inl ⟨_, sim_function_has_shape hO hR h⟩
  case have_shapes => exact .inl ⟨_, sim_have_shapes h⟩
  case all_have_shape => exact .inl ⟨_, sim_all_have_shape h⟩
  case bag_has_shape => exact .inl ⟨_, sim_bag_shape h⟩
  case map_has_shape => exact .inl ⟨_, sim_map_shape h⟩

/-- What the semantics determines of a question, it determines of every question that is the
same up to type instantiation. -/
theorem det_instance (hO : O.Sound) (hR : RespectsInstances O) {q q' : Question} {β : Bool}
    (h : O.Det q β) (hq : QS q q') : O.Det q' β :=
  det_of_steps (steps_all hO hR) h q' hq

/-- A value has a type in a type environment where it has a type that is the same up to type
instantiation in another. -/
theorem hasType_instance (hO : O.Sound) (hR : RespectsInstances O) {P : Program}
    (hP : NoModel P) {S : Scope} {t1 t2 : List TypeBinding} {v1 v2 : List Binding} {v : Value}
    {t u : Ty} {β : Bool} (ht : TR S t1 t t2 u) (hr : VRT S v1 v2)
    (h : O.Det (.has_type P (.Env t1 v1) v t) β) : O.Det (.has_type P (.Env t2 v2) v u) β :=
  det_instance hO hR h ⟨⟨rfl, hP⟩, eqv_refl v, S, ht, hr⟩

end Stainless.Instance
