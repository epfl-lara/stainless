/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Erasure
import Stainless.Typing.Base
import Stainless.Typing.Tuples
import Stainless.Resolve
import Stainless.Admissible

/-!
# Lambdas and applications under a context

The open rules for a lambda of one parameter and for its application, as the typing judgment
uses them.

The semantics types a closure on the values that aren't determined not to have the erased types
of its parameters, at the erased result type, as well as on those of the parameter types. So the
rule for lambdas is stated where the two agree: the parameter is of a type whose values the
semantics decides and that is its own erasure (`Ground`), and the
values of the result type are values of its erasure, which `Typing/Erasure.lean` proves of the
types of `Erasable`. The result type may refer to the parameter. The rule for applications is
the one for a result type that doesn't.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The open judgment in the environments of which `Φ` holds: what the judgment knows of the
environment where a subexpression is evaluated. -/
def SemTypedIn (O : Oracle) (P : Program) (Φ : Env → Prop) (Γ : List (Id × Ty)) (e : Expr)
    (T : Ty) : Prop :=
  ∀ env, Sat O P Γ env → Φ env → Reduces O P env e T

/-- The primitive types: a value has one by its shape. -/
inductive Prim : Ty → Prop
  | int : Prim .IntegerType
  | bool : Prim .BooleanType
  | unit : Prim .UnitType
  | char : Prim .CharType
  | real : Prim .RealType
  | string : Prim .StringType
  | bv {s w} : Prim (.BVType s w)
  | fp {e s} : Prim (.FPType e s)
  | rounding : Prim .RoundingModeType

/-- The primitive types, and the types of functions of one parameter from such a type to such a
type. The semantics decides their values, and they are their own erasure. -/
inductive Ground : Ty → Prop
  | prim {A} : Prim A → Ground A
  | fn {A B} : Ground A → Ground B → Ground (.FunctionType [A] B)

/-- A value has a primitive type by its shape, whatever the environment. -/
theorem Prim.hasType_env {O : Oracle} {P : Program} {A : Ty} (h : Prim A) {env env' : Env}
    {v : Value} (hv : HasType O P env v A) : HasType O P env' v A := by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

/-- The values of the shape of `T` (`has-shape`: without any refinements or invariants) are values
of `T`. The semantics asks of a closure that its results on the shapes of its parameter types be
of the shape of its result type, so the rules for lambdas take it of the parameter types. -/
def ShapeTyped (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env v, HasShape O P env v T → HasType O P env v T

/-- The values of `T` have its shape: the rules for lambdas take it of the erased result type. -/
def TypedShape (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env v, HasType O P env v T → HasShape O P env v T

theorem Prim.shapeTyped {O : Oracle} {P : Program} {A : Ty} (h : Prim A) :
    ShapeTyped O P A := fun _ _ hv => by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

theorem Prim.typedShape {O : Oracle} {P : Program} {A : Ty} (h : Prim A) :
    TypedShape O P A := fun _ _ hv => by
  have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
  refine Oracle.DetA.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

section
variable {O : Oracle} {P : Program}

theorem Ground.erase {A : Ty} (h : Ground A) : erase A = A := by
  induction h with
  | fn _ _ ihA ihB => simp [Stainless.Semantics.erase, erase_all, ihA, ihB]
  | prim h => cases h <;> simp [Stainless.Semantics.erase]

theorem Ground.notFree {A : Ty} (h : Ground A) (x : Id) : NotFree x A :=
  h.erase ▸ notFree_erase x A

theorem Ground.resolve (hO : O.Sound) {A : Ty} (h : Ground A) (tenv : List TypeBinding) :
    O.resolve tenv A = A := by
  induction h with
  | fn _ _ ihA ihB => rw [resolve_function hO, resolve_cons hO, resolve_nil hO, ihA, ihB]
  | prim h => cases h <;> rw [hO.resolve]

/-- A type of `Ground` matches itself in all type environments, pairing no variable. -/
theorem Ground.closed {A : Ty} (h : Ground A) : Closed A := by
  induction h with
  | prim h =>
    cases h <;> exact closed_shape (by intro x; simp) fun ta tb rho => by simp [pair_shape, pairs_if]
  | @fn A B _ _ ihA ihB =>
    refine closed_shape (by intro x; simp) fun ta tb rho => ?_
    have hl := closed_list [A] (fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ihA)
      ta tb rho
    simp only [pair_shape, hl, ihB ta tb rho, join_some_some, List.append_nil]

section
variable (hO : O.Sound) (hV : RespectsValues O)
include hO hV

/-! The questions at a type of `Ground` read no type parameter and no variable, so they have the
same answers in all environments. -/

theorem Ground.hasType_env {A : Ty} (hA : Ground A) {env env' : Env} {v : Value}
    (h : HasType O P env v A) : HasType O P env' v A := by
  obtain ⟨ta, v1⟩ := env; obtain ⟨tb, v2⟩ := env'
  exact det_respects hO hV h ⟨rfl, eqv_refl v, [], G.closed (hA.closed ta tb [])⟩

theorem Ground.hasShape_env {A : Ty} (hA : Ground A) {env env' : Env} {v : Value}
    (h : HasShape O P env v A) : HasShape O P env' v A := by
  obtain ⟨ta, v1⟩ := env; obtain ⟨tb, v2⟩ := env'
  exact det_respects hO hV h ⟨rfl, eqv_refl v, [], [], hA.closed ta tb []⟩

theorem Ground.mayHaveTypes_env {A : Ty} (hA : Ground A) {env env' : Env} {vs : List Value}
    (h : MayHaveTypes O P env vs [A]) : MayHaveTypes O P env' vs [A] := fun h' => by
  obtain ⟨ta, v1⟩ := env; obtain ⟨tb, v2⟩ := env'
  exact h (det_respects hO hV h' ⟨rfl, values_refl' vs, [],
    G.closed (closed_list [A] (fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact hA.closed) tb ta [])⟩)

theorem Ground.mayHaveShapes_env {A : Ty} (hA : Ground A) {env env' : Env} {vs : List Value}
    (h : MayHaveShapes O P env vs [A]) : MayHaveShapes O P env' vs [A] := fun h' => by
  obtain ⟨ta, v1⟩ := env; obtain ⟨tb, v2⟩ := env'
  exact h (det_respects hO hV h' ⟨rfl, values_refl' vs, [], [],
    closed_list [A] (fun t ht => by
      simp only [List.mem_singleton] at ht; subst ht; exact hA.closed) tb ta []⟩)

end

/-- The semantics decides whether values have one type whose values it decides. -/
theorem wf_haveTypes_single {A : Ty} {env : Env}
    (hw : ∀ v, O.WF (.has_type P env v A)) : ∀ vs, O.WF (.have_types P env vs [A])
  | [] => by wf_leaf
  | v :: rest => by
    have h2 : O.WF (.have_types P env rest []) := by cases rest <;> wf_leaf
    wf_of [hw v, h2]

/-- The semantics decides whether values have the shape of one type whose shapes it decides. -/
theorem wf_haveShapes_single {A : Ty} {env : Env}
    (hw : ∀ v, O.WF (.has_shape P env v A)) : ∀ vs, O.WF (.have_shapes P env vs [A])
  | [] => by wf_leaf
  | v :: rest => by
    have h2 : O.WF (.have_shapes P env rest []) := by cases rest <;> wf_leaf
    wf_of [hw v, h2]

/-- The semantics decides whether a value has the shape of a type of `Ground`, in a program whose
admissible closures have grounded types: a closure that isn't admissible has no function type. -/
theorem Ground.wf_shape (hO : O.Sound) {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {A : Ty}
    (h : Ground A) (env : Env) (v : Value) : O.WF (.has_shape P env v A) := by
  cases h with
  | prim h => cases h <;> wf_leaf
  | @fn A B hA hB =>
    by_cases ha : admissible O P (.FunctionType [A] B) v = true
    · exact (hAd.has_shape env v _ (Ground.fn hA hB).erase ha).wf
    · simp only [Bool.not_eq_true] at ha
      have ha' : admitted O P (O.resolve (env_types env) (.FunctionType [A] B)) v = false := by
        rw [(Ground.fn hA hB).resolve hO]; simp [admitted, ha]
      cases v <;> first | wf_leaf | exact Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, ha']

/-- The semantics decides whether a value has a type of `Ground`, in a program whose admissible
closures have grounded types. -/
theorem Ground.wf (hO : O.Sound) {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {A : Ty}
    (h : Ground A) (env : Env) (v : Value) : O.WF (.has_type P env v A) := by
  cases h with
  | prim h => cases h <;> wf_leaf
  | @fn A B hA hB =>
    by_cases ha : admissible O P (.FunctionType [A] B) v = true
    · exact (hAd.has_type env v _ (Ground.fn hA hB).erase ha).wf
    · simp only [Bool.not_eq_true] at ha
      have ha' : admitted O P (O.resolve (env_types env) (.FunctionType [A] B)) v = false := by
        rw [(Ground.fn hA hB).resolve hO]; simp [admitted, ha]
      cases v <;> first | wf_leaf | exact Oracle.WF.leaf fun _ _ => by simp [Oracle.rhsWith, ha']

/-- The values that aren't determined not to have a type of `Ground` are one value of it. -/
theorem mayHaveTypes_ground (hO : O.Sound) {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {vs : List Value}
    (h : MayHaveTypes O P env vs [A]) : ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
    have h2 : O.DetA (.have_types P env (w :: rest) []) false := Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the shape of a type of `Ground` are one value of
it. -/
theorem mayHaveShapes_ground (hO : O.Sound) {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {vs : List Value}
    (h : MayHaveShapes O P env vs [A]) : ∃ v, vs = [v] ∧ HasShape O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf_shape hO hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    have h2 : O.DetA (.have_shapes P env (w :: rest) []) false := Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the type of a parameter of a type of `Ground`
are one value of it. -/
theorem paramsMayHaveTypes_ground (hO : O.Sound) {A : Ty} (hA : Ground A) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {env : Env} {x : Id}
    {vs : List Value} (h : ParamsMayHaveTypes O P env vs [.Param x A]) :
    ∃ v, vs = [v] ∧ HasType O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
    cases β
    · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ.detA]; rfl
    · exact ⟨v, rfl, hβ.detA⟩
  | v :: w :: rest =>
    obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
    have h2 : O.DetA (.params_have_types P (env_bind env x v) (w :: rest) []) false :=
      Oracle.DetA.leaf fun _ _ => rfl
    refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h2, Bool.and_false]

theorem bind_all_single {x : Id} {v : Value} {bs : List Binding}
    (h : bind_all [x] [v] = .Ok bs) : bs = [.Binding x v] := by
  simp only [bind_all, Result.Ok.injEq] at h
  exact h.symm

/-- A function of one parameter of a type of `Ground` is a function of the erased type, when
the result type erases to a type of `Ground`, alike in every type environment. -/
theorem hasType_pi_ground (hO : O.Sound) (hV : RespectsValues O) {env : Env} {f : Value} {y : Id}
    {A B : Ty} {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hA : Ground A) (hB : Ground (erase B)) (hBr : ∀ tenv, erase (O.resolve tenv B) = erase B)
    (h : HasType O P env f (.PiType [.Param y A] B)) :
    HasType O P env f (.FunctionType [A] (erase B)) := by
  obtain ⟨params, body, cenv, rfl, hadm, heq, hpart, hterm⟩ := hasType_pi.mp h
  have hgA : erase_params (O.resolve_params (env_types env) [.Param y A]) = [A] := by
    rw [resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp [erase_params, hA.erase]
  have hsingle : ∀ {vs}, ¬ O.DetA (.have_types P env vs [A]) false →
      ∃ v, vs = [v] ∧ HasType O P env v A := fun hd => mayHaveTypes_ground hO hA hAd hd
  -- whenever the closure returns on a value of `A`, the result is of the erased result type
  have hres : ∀ vs fuel r, apply O.highA P true fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.DetA (.have_types P env vs [A]) false → HasType O P env r (erase B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := hsingle hd
    have := (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).2.1
      (by rw [hgA]; exact hA.mayHaveTypes_env hO hV hd)
    rw [hBr] at this
    exact hB.hasType_env hO hV this
  have hresS : ∀ vs fuel r, apply O.highA P true fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.DetA (.have_shapes P env vs [A]) false → HasShape O P env r (erase B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := mayHaveShapes_ground hO hA hAd hd
    have := (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).1
      (by rw [hgA]; exact hA.mayHaveShapes_env hO hV hd)
    rw [hBr] at this
    exact hB.hasShape_env hO hV this
  have hfun : O.DetA (.function_has_type P env (.ClosureV params body cenv) [A] (erase B))
      true := by
    refine Oracle.DetA.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases hr : apply_with O qa P true fuel (.ClosureV params body cenv) vs = .Ok r <;>
      simp [hr]
    have hr := hqa.apply_high hr
    rw [resolve_cons hO, resolve_nil hO, hA.resolve hO, hB.resolve hO]
    simp only [erase_all, hA.erase, hB.erase]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hd : O.DetA (.have_shapes P (.Env [] (env_vars env)) vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hB.hasShape_env hO hV
          (hresS vs fuel r hr (hA.mayHaveShapes_env hO hV hd)))]
    · by_cases hd : O.DetA (.have_types P (.Env [] (env_vars env)) vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hB.hasType_env hO hV
          (hres vs fuel r hr (hA.mayHaveTypes_env hO hV hd)))]
    · by_cases hd : O.DetA (.have_types P env vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hres vs fuel r hr hd)]
  have hterm' : O.DetA (.function_terminates P env (.ClosureV params body cenv) [A]) true := by
    cases P with
    | Program fs cs ss is eq ft =>
      cases ft
      · exact Oracle.DetA.leaf fun _ _ => rfl
      · refine Oracle.DetA.step fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.DetA
            (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs [A]) false
        · exact Or.inl (hqa _ _ hd)
        · obtain ⟨v, rfl, hv⟩ := hsingle hd
          obtain ⟨fuel, r, hr⟩ := hterm rfl [v]
            (paramsHaveTypes_cons.mpr ⟨hv, paramsHaveTypes_nil⟩).may
          exact Or.inr ⟨fuel, r, hqa.apply_low hr⟩
  have hE1 : erase (O.resolve (env_types env) (.PiType [.Param y A] B)) =
      erase (O.resolve (env_types env) (.FunctionType [A] (erase B))) := by
    rw [resolve_pi hO, resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO,
      resolve_function hO, resolve_cons hO, resolve_nil hO, hA.resolve hO, hB.resolve hO]
    simp only [Stainless.Semantics.erase, erase_params, erase_all, hA.erase, hBr, hB.erase]
  rw [Stainless.Equivalent.admitted_erase hE1] at hadm
  refine Oracle.DetA.step fun qa hqa => ?_
  simp only [Oracle.rhsWith]
  rw [hqa _ _ hfun, hqa _ _ hterm', heq, hgA, resolve_cons hO, resolve_nil hO, hA.resolve hO]
  simp [erase_all, hA.erase, hadm]

/-- The types whose values are values of their erasure, as `hasType_ground` proves, which is of
`Ground`, and that erase alike in every type environment (`Erasable.resolve`). -/
inductive Erasable : Ty → Prop
  | same {B} : Ground B → Erasable B
  | pi {y A B} : Ground A → Erasable B → Erasable (.PiType [.Param y A] B)
  | refine {x u p} : Erasable u → Erasable (.RefinementType x u p)

/-- A type of `Erasable` erases to a type of `Ground`. -/
theorem Erasable.ground {B : Ty} (hB : Erasable B) : Ground (erase B) := by
  induction hB with
  | same hB => rw [hB.erase]; exact hB
  | pi hA _ ih => simp only [Stainless.Semantics.erase, erase_params, hA.erase]; exact .fn hA ih
  | refine _ ih => simpa only [Stainless.Semantics.erase] using ih

/-- A type of `Erasable` erases alike in every type environment. -/
theorem Erasable.resolve (hO : O.Sound) {B : Ty} (hB : Erasable B) (tenv : List TypeBinding) :
    erase (O.resolve tenv B) = erase B := by
  induction hB with
  | same hB => rw [hB.resolve hO]
  | pi hA _ ih =>
    rw [resolve_pi hO, resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp only [Stainless.Semantics.erase, erase_params, ih]
  | refine _ ih =>
    rw [resolve_refinement hO]
    simp only [Stainless.Semantics.erase, ih]

/-- A value of a type of `Erasable` is a value of the erased type. -/
theorem hasType_ground (hO : O.Sound) (hV : RespectsValues O) {env : Env} {v : Value} {B : Ty}
    (hB : Erasable B) {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (h : HasType O P env v B) : HasType O P env v (erase B) := by
  induction hB generalizing v with
  | same hB => rw [hB.erase]; exact h
  | pi hA hB' _ =>
    simp only [Stainless.Semantics.erase, erase_params, hA.erase]
    exact hasType_pi_ground hO hV (hAd := hAd) hA hB'.ground (hB'.resolve hO) h
  | refine _ ih =>
    simp only [Stainless.Semantics.erase]
    exact ih (hasType_refinement.mp h).1

/-- Pi introduction under a context, for a parameter of a type of `Ground` and a result type of
`Erasable`, whose values are values of its erasure. The result type may refer to the
parameter. -/
theorem semTyped_lam (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {body : Expr} (hA : Ground A) (hE : Erasable B)
    (hsA : ShapeTyped O P A) (hsB : TypedShape O P (erase B))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B)
    (hadm : LamAdmissible O P [.Param x A] body (.PiType [.Param x A] B)) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have body_reduces : ∀ v, HasType O P env v A → Reduces O P (env_bind env x v) body B :=
    fun v hv => hb _ ⟨env, v, rfl, hs, hasType_bind hO hV (hA.notFree x) hv⟩ (hΦ env v hφ)
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  have hres : ∀ v r, HasType O P env v A → EvalsH O P (env_bind env x v) body r →
      HasType O P env r (erase B) := fun v r hv hr => by
    obtain ⟨r', hr', ht⟩ := body_reduces v hv
    rw [EvalsH.unique hO hr hr'.toH]
    exact hasType_of_bind hO hV (notFree_erase x B) (hasType_ground hO hV hE hAd ht)
  have hgA : erase_params (O.resolve_params (env_types env) [.Param x A]) = [A] := by
    rw [resolve_params_cons hO, resolve_params_nil hO, hA.resolve hO]
    simp [erase_params, hA.erase]
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_) (hadm _)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO,
      hA.resolve hO]
    simp [erase_all, erase_params]
  · rw [hgA] at hvs
    rw [hE.resolve hO]
    obtain ⟨v, rfl, hv⟩ := mayHaveTypes_ground hO hA hAd (hA.mayHaveTypes_env hO hV hvs (env' := env))
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hE.ground.hasType_env hO hV (hres v r hv hr)
  · rw [hgA] at hvs
    rw [hE.resolve hO]
    obtain ⟨v, rfl, hv⟩ :=
      mayHaveShapes_ground hO hA hAd (hA.mayHaveShapes_env hO hV hvs (env' := env))
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hE.ground.hasShape_env hO hV (hsB env r (hres v r (hsA env v hv) hr))
  · obtain ⟨v, rfl, hv⟩ := paramsMayHaveTypes_ground hO hA hAd hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv]
    exact body_reduces v hv

/-- Pi introduction under a context, for a parameter of any type, such as a refinement type or
one that refers to the variables of the context. The semantics types a closure on the values
that aren't determined not to have the parameter's type, so the rule asks that these values have
it (the semantics decides the type), and it asks of the results on the values of the erased
parameter type that they be values of the erased result type. -/
theorem semTyped_lamGen (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {body : Expr} (hxA : NotFree x A)
    (hdec : ∀ env, Sat O P Γ env → Φ env → ∀ v,
      ParamsMayHaveTypes O P env [v] [.Param x A] → HasType O P env v A)
    (herased : ∀ env, Sat O P Γ env → Φ env → ∀ v r,
      MayHaveTypes O P (.Env [] (env_vars env)) [v] [erase (O.resolve (env_types env) A)] →
      EvalsH O P (env_bind env x v) body r →
      HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) B)))
    (hshape : ∀ env, Sat O P Γ env → Φ env → ∀ v r,
      MayHaveShapes O P (.Env [] (env_vars env)) [v] [erase (O.resolve (env_types env) A)] →
      EvalsH O P (env_bind env x v) body r →
      HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) B)))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B)
    (hadm : LamAdmissible O P [.Param x A] body (.PiType [.Param x A] B)) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_) (hadm _)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO]
    simp [erase_all, erase_params]
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact herased env hs hφ v r
        (by simpa [resolve_params_cons hO, resolve_params_nil hO, erase_params] using hvs) hr
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact hshape env hs hφ v r
        (by simpa [resolve_params_cons hO, resolve_params_nil hO, erase_params] using hvs) hr
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv]
      exact hb _ ⟨env, v, rfl, hs, hasType_bind hO hV hxA (hdec env hs hφ v hvs)⟩ (hΦ env v hφ)

/-- Pi elimination under a context, for a function of one parameter whose result type doesn't
refer to it. -/
theorem semTyped_app (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {f a : Expr} (hx : NotFree x B)
    (hf : SemTypedIn O P Φ Γ f (.PiType [.Param x A] B)) (ha : SemTypedIn O P Φ Γ a A) :
    SemTypedIn O P Φ Γ (.Application f [a]) B := by
  intro env hs hφ
  obtain ⟨fv, hfv, hpi⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  refine reduces_app_weak hO hV hT (fun y hy => ?_) hfv hpi
    (evalsList_cons hO hav evalsList_nil)
    (paramsHaveTypes_cons.mpr ⟨hA, paramsHaveTypes_nil⟩)
  simp only [param_ids, List.mem_singleton] at hy
  exact hy ▸ hx

/-- The type `B'` is `B` with the variable `x` read as `z`: the two match, pairing `x` with `z`
and every other free variable with itself. This is SystemFR's substitution of a variable for
the parameter in the result type of an application. -/
def Renames (x z : Id) (B B' : Ty) : Prop :=
  ∀ tys, ∃ ps, pair_type tys tys [] B B' = some ps ∧
    ∀ a b, IdPair.IdPair a b ∈ ps → (a = x ∧ b = z) ∨ (a = b ∧ a ≠ x)

theorem lookup_of_evals_var {tys : List TypeBinding} {vars : List Binding} {z : Id} {v : Value}
    (h : Evals O P (.Env tys vars) (.Variable z) v) : lookup_var vars z = .Ok v := by
  obtain ⟨n, hn⟩ := h
  rw [eval] at hn
  simpa [env_vars] using hn

/-- Pi elimination under a context, SystemFR's rule for dependent function types, for an
argument that is a variable: the result has the result type with the parameter read as the
argument. -/
theorem semTyped_app_var (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {x z : Id} {A B B' : Ty} {f : Expr}
    (hr : Renames x z B B') (hf : SemTypedIn O P Φ Γ f (.PiType [.Param x A] B))
    (ha : SemTypedIn O P Φ Γ (.Variable z) A) :
    SemTypedIn O P Φ Γ (.Application f [.Variable z]) B' := by
  intro env hs hφ
  obtain ⟨fv, hfv, hpi⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  cases env with
  | Env tys vars =>
    refine reduces_app_match hO hV hT hfv hpi (evalsList_cons hO hav evalsList_nil)
      (paramsHaveTypes_cons.mpr ⟨hA, paramsHaveTypes_nil⟩) fun bs hbs => ?_
    simp only [param_ids] at hbs
    rw [bind_all_single hbs]
    obtain ⟨ps, hps, hp⟩ := hr tys
    refine ⟨[], ps, hps, Rel.of_captures ((captures_iff _ _ _).2 fun a b hm => ?_)⟩
    rw [lookup_eq]
    rcases hp a b hm with ⟨rfl, rfl⟩ | ⟨rfl, hne⟩
    · rw [lookup_of_evals_var hav]
      simp [append_env, lookup_var, lk, eqv_refl]
    · have : lookup_var (append_env [.Binding x av] vars) a = lookup_var vars a :=
        lookup_cons_ne hne
      rw [this]
      cases hl : lookup_var vars a
      · simp [lk, eqv_refl]
      · simp [lk]
      · exact absurd hl (lookup_not_oof _ _)

/-- A value of a type of functions is a closure that returns, on a value of the parameter type,
a value of the result type. -/
theorem hasType_function_inv (hT : Total P) {env : Env} {f : Value} {A B : Ty}
    (h : HasType O P env f (.FunctionType [A] B)) {v : Value} (hv : HasType O P env v A) :
    ∃ fuel r, apply O.lowA P true fuel f [v] = .Ok r ∧ HasType O P env r B := by
  have hvs : MayHaveTypes O P env [v] [A] :=
    (haveTypes_cons.mpr ⟨hv, haveTypes_nil⟩).may
  have := h.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  simp only [Oracle.rhsWith] at this
  cases f <;> try cases this
  rename_i params body cenv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨-, hF⟩, hterm, -⟩ := this
  have hF' := (Oracle.fillA_true (g := listTyping) rfl).mp hF
  have hterm' := (Oracle.fillA_true (g := listTyping) rfl).mp hterm
  have h1 := hF'.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  have h2 := hterm'.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
  cases P with
  | Program fs cs ss is eq ft =>
    cases hT
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h1 h2
    have h2 := h2 [v]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    rcases h2 with h2 | ⟨fuel, r, hr⟩
    · exact absurd (upper_have_types.mpr hvs) (upper_ne h2)
    · have h1 := h1 [v] fuel r
      simp only [hr, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at h1
      rcases h1.2.2 with h3 | h3
      · exact absurd (upper_have_types.mpr hvs) (upper_ne h3)
      · refine ⟨fuel, r, ?_, upper_has_type.mp h3⟩
        rw [apply_lowA]
        rw [show O.fillA listTyping = upper O from rfl,
          apply_with_congr' (fun _ => (agree_upper_low : AgreeGuard (upper O) _))] at hr
        exact hr

/-- The elimination of a type of functions under a context. -/
theorem semTyped_app_fn (hO : O.Sound) (hT : Total P) {Φ : Env → Prop} {Γ : List (Id × Ty)}
    {A B : Ty} {f a : Expr} (hf : SemTypedIn O P Φ Γ f (.FunctionType [A] B))
    (ha : SemTypedIn O P Φ Γ a A) : SemTypedIn O P Φ Γ (.Application f [a]) B := by
  intro env hs hφ
  obtain ⟨fv, ⟨n, hn⟩, hfn⟩ := hf env hs hφ
  obtain ⟨av, hav, hA⟩ := ha env hs hφ
  obtain ⟨m, hm⟩ := evalsList_cons hO hav evalsList_nil
  obtain ⟨k, r, hk, hr⟩ := hasType_function_inv hT hfn hA
  refine ⟨r, ⟨max (max n m) k, ?_⟩, hr⟩
  rw [eval, eval_mono hO (by omega) hn]
  dsimp only
  rw [eval_list_mono hO (by omega) hm]
  exact apply_mono hO (by omega) hk


end

end Stainless.Typing
