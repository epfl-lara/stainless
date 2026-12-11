/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Erasure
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
  have := hv.rhs (Oracle.consistent_fill fun _ => false)
  refine Oracle.Det.leaf fun _ _ => ?_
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
  have := hv.rhs (Oracle.consistent_fill fun _ => false)
  refine Oracle.Det.leaf fun _ _ => ?_
  cases h <;> simpa only [Oracle.rhsWith] using this

theorem Prim.typedShape {O : Oracle} {P : Program} {A : Ty} (h : Prim A) :
    TypedShape O P A := fun _ _ hv => by
  have := hv.rhs (Oracle.consistent_fill fun _ => false)
  refine Oracle.Det.leaf fun _ _ => ?_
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

/-- The semantics decides whether a value has the shape of a type of `Ground`. -/
theorem Ground.wf_shape {A : Ty} (h : Ground A) : ∀ (P : Program) (env : Env) (v : Value),
    O.WF (.has_shape P env v A) := by
  induction h with
  | prim h => intro P env v; cases h <;> wf_leaf
  | @fn A B hA hB ihA ihB =>
    intro P env v
    have hF : O.WF (.function_has_shape P env v [A] B) := by
      refine Oracle.WF.intro fun qa hqa => ?_
      simp only [Oracle.rhsWith]
      have e1 : ∀ vs, qa (.have_shapes P env vs [A]) = O.detAnswer (.have_shapes P env vs [A]) :=
        fun vs => (wf_haveShapes_single (ihA P env) vs).agree hqa Oracle.consistent_detAnswer
      have e2 : ∀ r, qa (.has_shape P env r B) = O.detAnswer (.has_shape P env r B) :=
        fun r => (ihB P env r).agree hqa Oracle.consistent_detAnswer
      rw [decide_eq_decide]
      refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r => ?_
      rw [e1, e2]
    cases v <;> first | wf_leaf | wf_of [hF]

/-- The semantics decides whether a value has a type of `Ground`. For a type of functions, it
asks only whether values have the parameter type and the result type, which it decides. -/
theorem Ground.wf {A : Ty} (h : Ground A) : ∀ (P : Program) (env : Env) (v : Value),
    O.WF (.has_type P env v A) := by
  induction h with
  | prim h => intro P env v; cases h <;> wf_leaf
  | @fn A B hA hB ihA ihB =>
    intro P env v
    have eA : erase_all [A] = [A] := by simp [erase_all, hA.erase]
    have hF : O.WF (.function_has_type P env v [A] B) := by
      refine Oracle.WF.intro fun qa hqa => ?_
      simp only [Oracle.rhsWith]
      have e1 : ∀ Q vs, qa (.have_types Q env vs [A]) = O.detAnswer (.have_types Q env vs [A]) :=
        fun Q vs => (wf_haveTypes_single (ihA Q env) vs).agree hqa Oracle.consistent_detAnswer
      have e2 : ∀ Q r, qa (.has_type Q env r B) = O.detAnswer (.has_type Q env r B) :=
        fun Q r => (ihB Q env r).agree hqa Oracle.consistent_detAnswer
      have e3 : ∀ vs, qa (.have_shapes P env vs [A]) = O.detAnswer (.have_shapes P env vs [A]) :=
        fun vs => (wf_haveShapes_single (hA.wf_shape P env) vs).agree hqa
          Oracle.consistent_detAnswer
      have e4 : ∀ r, qa (.has_shape P env r B) = O.detAnswer (.has_shape P env r B) :=
        fun r => (hB.wf_shape P env r).agree hqa Oracle.consistent_detAnswer
      rw [decide_eq_decide]
      refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r => ?_
      rw [eA, hB.erase, e1, e2, e3, e4]
    have hT : O.WF (.function_terminates P env v [A]) := by
      cases P with
      | Program fs cs ss is eq ft =>
        cases ft
        · wf_leaf
        · refine Oracle.WF.intro fun qa hqa => ?_
          simp only [Oracle.rhsWith]
          have e1 : ∀ vs, qa (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs [A]) =
              O.detAnswer (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs [A]) :=
            fun vs => (wf_haveTypes_single (ihA _ env) vs).agree hqa Oracle.consistent_detAnswer
          rw [decide_eq_decide]
          refine forall_congr' fun vs => ?_
          rw [e1 vs]
    cases v <;> first | wf_leaf | wf_of [hF, hT]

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

/-- The values that aren't determined not to have the shape of a type of `Ground` are one value of
it. -/
theorem mayHaveShapes_ground {A : Ty} (hA : Ground A) {env : Env} {vs : List Value}
    (h : MayHaveShapes O P env vs [A]) : ∃ v, vs = [v] ∧ HasShape O P env v A := by
  match vs with
  | [] => exact absurd (Oracle.Det.leaf fun _ _ => rfl) h
  | [v] =>
    obtain ⟨β, hβ⟩ := hA.wf_shape (O := O) P env v
    cases β
    · refine absurd (Oracle.Det.step fun qa hqa => ?_) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ hβ]; rfl
    · exact ⟨v, rfl, hβ⟩
  | v :: w :: rest =>
    have h2 : O.Det (.have_shapes P env (w :: rest) []) false := Oracle.Det.leaf fun _ _ => rfl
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
theorem semTyped_lam (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {Γ : List (Id × Ty)} {x : Id} {A B : Ty} {body : Expr} (hA : Ground A)
    (hx : NotFree x (erase B)) (hB : ∀ env r, HasType O P env r B → HasType O P env r (erase B))
    (hsA : ShapeTyped O P A) (hsB : TypedShape O P (erase B))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have body_reduces : ∀ v, HasType O P env v A → Reduces O P (env_bind env x v) body B :=
    fun v hv => hb _ ⟨env, v, rfl, hs, hasType_bind hO hV (hA.notFree x) hv⟩ (hΦ env v hφ)
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  have hres : ∀ v r, HasType O P env v A → Evals O P (env_bind env x v) body r →
      HasType O P env r (erase B) := fun v r hv hr => by
    obtain ⟨r', hr', ht⟩ := body_reduces v hv
    rw [Evals.unique hO hr hr']
    exact hasType_of_bind hO hV hx (hB _ _ ht)
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO,
      hA.resolve hO]
    simp [erase_all, erase_params]
  · simp only [erase_params, hA.erase] at hvs
    obtain ⟨v, rfl, hv⟩ := mayHaveTypes_ground hA hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hres v r hv hr
  · simp only [erase_params, hA.erase] at hvs
    obtain ⟨v, rfl, hv⟩ := mayHaveShapes_ground hA hvs
    simp only [param_ids] at hbs
    rw [bind_all_single hbs, henv] at hr
    exact hsB env r (hres v r (hsA env v hv) hr)
  · obtain ⟨v, rfl, hv⟩ := paramsMayHaveTypes_ground hA hvs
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
    (herased : ∀ env, Sat O P Γ env → Φ env → ∀ v r, MayHaveTypes O P env [v] [erase A] →
      Evals O P (env_bind env x v) body r → HasType O P env r (erase B))
    (hshape : ∀ env, Sat O P Γ env → Φ env → ∀ v r,
      MayHaveShapes O P env [v] [erase A] →
      Evals O P (env_bind env x v) body r → HasShape O P env r (erase B))
    (hΦ : ∀ env v, Φ env → Φ' (env_bind env x v))
    (hb : SemTypedIn O P Φ' ((x, A) :: Γ) body B) :
    SemTypedIn O P Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B) := by
  intro env hs hφ
  have henv : ∀ v, Env.Env (env_types env) (append_env [.Binding x v] (env_vars env)) =
      env_bind env x v := fun v => by cases env; rfl
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_)
  · simp only [param_types]
    rw [resolve_cons hO, resolve_nil hO, resolve_params_cons hO, resolve_params_nil hO]
    simp [erase_all, erase_params]
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact herased env hs hφ v r (by simpa [erase_params] using hvs) hr
  · simp only [param_ids] at hbs
    match vs, hbs with
    | [v], hbs =>
      rw [bind_all_single hbs, henv] at hr
      exact hshape env hs hφ v r (by simpa [erase_params] using hvs) hr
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
  ∃ ps, pair_type [] B B' = some ps ∧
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
    obtain ⟨ps, hps, hp⟩ := hr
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
    ∃ fuel r, apply O P fuel f [v] = .Ok r ∧ HasType O P env r B := by
  have hvs : MayHaveTypes O P env [v] [A] :=
    (haveTypes_cons.mpr ⟨hv, haveTypes_nil⟩).may
  have := h.rhs (Oracle.consistent_fill _ : O.Consistent (upper O))
  simp only [Oracle.rhsWith] at this
  cases f <;> try cases this
  rename_i params body cenv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨-, hF⟩, hterm⟩ := this
  have hF' := (Oracle.fill_true (g := listTyping) rfl).mp hF
  have hterm' := (Oracle.fill_true (g := listTyping) rfl).mp hterm
  have h1 := hF'.rhs (Oracle.consistent_fill _ : O.Consistent (upper O))
  have h2 := hterm'.rhs (Oracle.consistent_fill _ : O.Consistent (upper O))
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
      · exact ⟨fuel, r, hr, upper_has_type.mp h3⟩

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
    refine (hpart [v] fuel r [.Binding y v] (by simp [param_ids, bind_all]) hr).2.1 ?_
    simp only [erase_params, hA.erase]
    exact hd
  have hresS : ∀ vs fuel r, apply O P fuel (.ClosureV params body cenv) vs = .Ok r →
      ¬ O.Det (.have_shapes P env vs [A]) false → HasShape O P env r (erase B) := by
    intro vs fuel r hr hd
    obtain ⟨v, rfl, -⟩ := mayHaveShapes_ground hA hd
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
    refine ⟨?_, ?_⟩
    · by_cases hd : O.Det (.have_shapes P env vs [A]) false
      · simp [hqa _ _ hd]
      · simp [hqa _ _ (hresS vs fuel r hr hd)]
    · by_cases hd : O.Det (.have_types P env vs [A]) false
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
