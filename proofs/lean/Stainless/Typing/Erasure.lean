/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrows

/-!
# The values of a type are values of its erasure

The semantics types a closure at the erased result type as well as at the result type, so the
rule for lambdas needs that the values of the result type are values of its erasure
(`hasType_erase`). That holds of the types of `Erasable`: those that are their own erasure, the
types of functions of one parameter of a type of `Ground`, whatever their result type, and the
refinements of such types.

It doesn't hold of every type. The erasure of a type of functions has the erased types of the
parameters, which have more values than the parameters do, so a function of a refined parameter
needn't be one of the erased parameter.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

theorem erase_all_append_types : ∀ (xs ys : List Ty),
    erase_all (append_types xs ys) = append_types (erase_all xs) (erase_all ys)
  | [], ys => by simp [append_types, erase_all]
  | x :: xs, ys => by simp [append_types, erase_all, erase_all_append_types xs ys]

mutual
/-- Erasure is idempotent. -/
theorem erase_erase : ∀ T : Ty, erase (erase T) = erase T
  | .TupleType ts => by simp [erase, erase_all_erase_all ts]
  | .SetType u => by simp [erase, erase_erase u]
  | .BagType u => by simp [erase, erase_erase u]
  | .MapType u w => by simp [erase, erase_erase u, erase_erase w]
  | .FunctionType ts u => by simp [erase, erase_all_erase_all ts, erase_erase u]
  | .ADTType _ ts => by simp [erase, erase_all_erase_all ts]
  | .RefinementType _ u _ => by simp [erase, erase_erase u]
  | .PiType ps u => by simp [erase, erase_all_erase_params ps, erase_erase u]
  | .SigmaType ps u => by
    simp [erase, erase_all_append_types, erase_all_erase_params ps, erase_all, erase_erase u]
  | .ArrayType u => by simp [erase, erase_erase u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp [erase]

theorem erase_all_erase_all : ∀ ts : List Ty, erase_all (erase_all ts) = erase_all ts
  | [] => by simp [erase_all]
  | t :: ts => by simp [erase_all, erase_erase t, erase_all_erase_all ts]

theorem erase_all_erase_params : ∀ ps : List Param, erase_all (erase_params ps) = erase_params ps
  | [] => by simp [erase_all, erase_params]
  | .Param _ t :: ps => by
    simp [erase_all, erase_params, erase_erase t, erase_all_erase_params ps]
end

section
variable {O : Oracle} {P : Program}

/-- A function of one parameter of a type of `Ground` is a function of the erased type. -/
theorem hasType_pi_erase (hO : O.Sound) {env : Env} {f : Value} {y : Id} {A B : Ty}
    (hA : Ground A) (h : HasType O P env f (.PiType [.Param y A] B)) :
    HasType O P env f (.FunctionType [A] (erase B)) := by
  obtain ⟨params, body, cenv, rfl, heq, hpart, hterm⟩ := hasType_pi.mp h
  have hsingle : ∀ {vs}, ¬ O.Det (.have_types P env vs [A]) false →
      ∃ v, vs = [v] ∧ HasType O P env v A := fun hd => mayHaveTypes_ground hA hd
  -- whenever the closure returns on a value of `A`, the result is of the erased result type
  have hres : ∀ vs fuel r, apply O P fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.Det (.have_types P env vs [A]) false → HasType O P env r (erase B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := hsingle hd
    refine (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).1 ?_
    simp only [erase_params, hA.erase]
    exact hd
  have hfun : O.Det (.function_has_type P env (.ClosureV params body cenv) [A] (erase B))
      true := by
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases hr : apply O P fuel (.ClosureV params body cenv) vs = .Ok r <;> simp [hr]
    simp only [erase_all, hA.erase, erase_erase]
    by_cases hd : O.Det (.have_types P env vs [A]) false
    · simp [hqa _ _ hd]
    · simp [hqa _ _ (hres vs fuel r hr hd)]
  have hterm' : O.Det (.function_terminates P env (.ClosureV params body cenv) [A]) true := by
    cases P with
    | Program fs cs ss is eq ft =>
      cases ft
      · exact Oracle.Det.leaf fun _ _ => rfl
      · refine Oracle.Det.step fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.Det
            (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs [A]) false
        · exact Or.inl (hqa _ _ hd)
        · obtain ⟨v, rfl, hv⟩ := hsingle hd
          exact Or.inr (hterm rfl [v]
            (paramsHaveTypes_cons.mpr ⟨hv, paramsHaveTypes_nil⟩).may)
  refine Oracle.Det.step fun qa hqa => ?_
  simp only [Oracle.rhsWith]
  rw [hqa _ _ hfun, hqa _ _ hterm']
  simp only [Bool.and_true, decide_eq_true_eq]
  rw [heq, resolve_params_cons hO, resolve_params_nil hO, resolve_cons hO, resolve_nil hO,
    hA.resolve hO]
  simp [erase_params, erase_all]

/-- The types whose values are values of their erasure, as `hasType_erase` proves. -/
inductive Erasable : Ty → Prop
  | same {B} : erase B = B → Erasable B
  | pi {y A B} : Ground A → Erasable (.PiType [.Param y A] B)
  | refine {x u p} : Erasable u → Erasable (.RefinementType x u p)

/-- A value of a type of `Erasable` is a value of the erasure of the type. -/
theorem hasType_erase (hO : O.Sound) {env : Env} {v : Value} {B : Ty} (hB : Erasable B)
    (h : HasType O P env v B) : HasType O P env v (erase B) := by
  induction hB with
  | same he => rw [he]; exact h
  | pi hA =>
    simp only [erase, erase_params, hA.erase]
    exact hasType_pi_erase hO hA h
  | refine _ ih =>
    simp only [erase]
    exact ih (hasType_refinement.mp h).1

end

end Stainless.Typing
