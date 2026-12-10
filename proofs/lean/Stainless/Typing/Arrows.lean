/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening
import Stainless.Typing.Base
import Stainless.Typing.Tuples
import Stainless.Resolve

/-!
# Lambdas and applications under a context

The open rules for a lambda of one parameter and for its application, as the typing judgment
uses them.

The semantics types a closure on the values that aren't determined not to have the erased types
of its parameters, at the erased result type, as well as on those of the parameter types. So the
rule for lambdas is stated where the two agree: the parameter is of a type whose values the
semantics decides and that is its own erasure (`Ground`: integers, Booleans, unit), and the
values of the result type are values of its erasure, which `Typing/Erasure.lean` proves of the
types of `Erasable`. The result type may refer to the parameter. The rule for applications is
the one for a result type that doesn't.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The types of integers, Booleans and unit. The semantics decides their values, and they are
their own erasure. -/
inductive Ground : Ty → Prop
  | int : Ground .IntegerType
  | bool : Ground .BooleanType
  | unit : Ground .UnitType

section
variable {O : Oracle} {P : Program}

theorem Ground.erase {A : Ty} (h : Ground A) : erase A = A := by
  cases h <;> simp [Stainless.Semantics.erase]

theorem Ground.notFree {A : Ty} (h : Ground A) (x : Id) : NotFree x A := by
  intro ps hps
  cases h <;> simp [pair_type] at hps <;> subst hps <;> simp

theorem Ground.resolve (hO : O.Sound) {A : Ty} (h : Ground A) (tenv : List TypeBinding) :
    O.resolve tenv A = A := by
  cases h <;> rw [hO.resolve]

/-- The semantics decides whether a value has a type of `Ground`. -/
theorem Ground.wf {A : Ty} (h : Ground A) (env : Env) (v : Value) :
    O.WF (.has_type P env v A) := by
  cases h <;> exact ⟨_, Oracle.Det.leaf fun _ _ => rfl⟩

/-- The values that aren't determined not to have a type of `Ground` are one value of it. -/
theorem mayHaveTypes_ground {A : Ty} (hA : Ground A) {env : Env} {vs : List Value}
    (h : MayHaveTypes O P env vs [A]) : ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.Det.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf (O := O) (P := P) env v
    cases β
    · refine absurd (Oracle.Det.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ]; rfl
    · exact ⟨v, rfl, hβ⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf (O := O) (P := P) env v
    have h2 : O.Det (.have_types P env (w :: rest) []) false := Oracle.Det.leaf fun _ _ => rfl
    refine absurd (Oracle.Det.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the type of a parameter of a type of `Ground`
are one value of it. -/
theorem paramsMayHaveTypes_ground {A : Ty} (hA : Ground A) {env : Env} {x : Id}
    {vs : List Value} (h : ParamsMayHaveTypes O P env vs [.Param x A]) :
    ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.Det.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf (O := O) (P := P) env v
    cases β
    · refine absurd (Oracle.Det.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ]; rfl
    · exact ⟨v, rfl, hβ⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf (O := O) (P := P) env v
    have h2 : O.Det (.params_have_types P (env_bind env x v) (w :: rest) []) false :=
      Oracle.Det.leaf fun _ _ => rfl
    refine absurd (Oracle.Det.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

theorem bind_all_single {x : Id} {v : Value} {bs : List Binding}
    (h : bind_all [x] [v] = .Ok bs) : bs = [.Binding x v] := by
  simp only [bind_all, Result.Ok.injEq] at h
  exact h.symm

/-- Pi introduction under a context, for a parameter of a type of `Ground` and a result type
whose values are values of its erasure. The result type may refer to the parameter. -/
theorem semTyped_lam (hO : O.Sound) (hV : RespectsValues O) {Γ : List (Id × Ty)} {x : Id}
    {A B : Ty} {body : Expr} (hA : Ground A) (hx : NotFree x (erase B))
    (hB : ∀ env r, HasType O P env r B → HasType O P env r (erase B))
    (hb : SemTyped O P ((x, A) :: Γ) body B) :
    SemTyped O P Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs
  have body_reduces : ∀ v, HasType O P env v A → Reduces O P (env_bind env x v) body B :=
    fun v hv => hb _ ⟨env, v, rfl, hs, hasType_bind hO hV (hA.notFree x) hv⟩
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs hvs hbs => ?_)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO,
      hA.resolve hO]
    simp [erase_all, erase_params]
  · simp only [erase_params, hA.erase] at hvs
    obtain ⟨v, rfl, hv⟩ := mayHaveTypes_ground hA hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    obtain ⟨r', hr', ht⟩ := body_reduces v hv
    rw [Evals.unique hO hr hr']
    exact hasType_of_bind hO hV hx (hB _ _ ht)
  · obtain ⟨v, rfl, hv⟩ := paramsMayHaveTypes_ground hA hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv]
    exact body_reduces v hv

/-- Pi elimination under a context, for a function of one parameter whose result type doesn't
refer to it. -/
theorem semTyped_app (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {f a : Expr} (hx : NotFree x B)
    (hf : SemTyped O P Γ f (.PiType [.Param x A] B)) (ha : SemTyped O P Γ a A) :
    SemTyped O P Γ (.Application f [a]) B := by
  intro env hs
  obtain ⟨fv, hfv, hpi⟩ := hf env hs
  obtain ⟨av, hav, hA⟩ := ha env hs
  refine reduces_app_weak hO hV hT (fun y hy => ?_) hfv hpi
    (evalsList_cons hO hav evalsList_nil)
    (paramsHaveTypes_cons.mpr ⟨hA, paramsHaveTypes_nil⟩)
  simp only [param_ids, List.mem_singleton] at hy
  exact hy ▸ hx

end

end Stainless.Typing
