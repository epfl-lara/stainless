/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Calls

/-!
# Lambdas of several parameters

The open rules for a lambda of several parameters of types of `Ground` (`semTyped_lams (hAd := hAd)`) and for
its application where the result type doesn't refer to the parameters (`semTyped_apps`). The
types of `Ground` don't refer to variables, so the parameters' types don't refer to the other
parameters, and the semantics decides the values of these types, which are their own erasure:
the semantics' typing of the closure on the values that aren't determined not to have the
erased parameter types is its typing on values of the parameter types.

The body of the lambda is typed in the context that binds the parameters, the first one most
recently (`paramsCtx`), as the environment of the body does (`append_env`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The parameters are of types of `Ground`. -/
inductive GroundParams : List Param → Prop
  | nil : GroundParams []
  | cons {x : Id} {A : Ty} {ps : List Param} : Ground A → GroundParams ps →
      GroundParams (.Param x A :: ps)

/-- The context that binds the parameters, the first one most recently. -/
def paramsCtx : List Param → List (Id × Ty)
  | [] => []
  | .Param x A :: ps => (x, A) :: paramsCtx ps

theorem erase_all_param_types : ∀ ps : List Param, erase_all (param_types ps) = erase_params ps
  | [] => by simp [erase_all, param_types, erase_params]
  | .Param _ _ :: ps => by
    simp [erase_all, param_types, erase_params, erase_all_param_types ps]

theorem param_types_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => by simp [param_types]
  | .Param _ _ :: ps => by simp [param_types, param_types_length ps]

namespace GroundParams

theorem erase : ∀ {ps : List Param}, GroundParams ps → erase_params ps = param_types ps
  | _, .nil => by simp [erase_params, param_types]
  | _, .cons hA hps => by simp [erase_params, param_types, hA.erase, hps.erase]

theorem mem {ps : List Param} (h : GroundParams ps) : ∀ A ∈ param_types ps, Ground A := by
  induction h with
  | nil => simp [param_types]
  | cons hA _ ih =>
    simp only [param_types, List.mem_cons]
    rintro A (rfl | hm)
    · exact hA
    · exact ih A hm

variable {O : Oracle} {P : Program}

theorem resolve (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ps : List Param}, GroundParams ps → O.resolve_params tenv ps = ps
  | _, .nil => resolve_params_nil hO tenv
  | _, .cons hA hps => by rw [resolve_params_cons hO, hA.resolve hO, hps.resolve hO tenv]

theorem resolve_all (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ {ps : List Param}, GroundParams ps → O.resolve_all tenv (param_types ps) = param_types ps
  | _, .nil => by simp only [param_types]; exact resolve_nil hO tenv
  | _, .cons hA hps => by
    simp only [param_types]
    rw [resolve_cons hO, hA.resolve hO, hps.resolve_all hO tenv]

end GroundParams

section
variable {O : Oracle} {P : Program}

theorem ArgsHaveTypes.imp {env env' : Env} : ∀ {vs : List Value} {As : List Ty},
    (∀ v A, A ∈ As → HasType O P env v A → HasType O P env' v A) →
    ArgsHaveTypes O P env vs As → ArgsHaveTypes O P env' vs As
  | _, _, _, .nil => .nil
  | _, _, h, .cons hv hvs =>
    .cons (h _ _ List.mem_cons_self hv)
      (ArgsHaveTypes.imp (fun v A hA => h v A (List.mem_cons_of_mem _ hA)) hvs)

/-- The values that aren't determined not to have the types of `Ground` have them. -/
theorem mayHaveTypes_grounds (hO : O.Sound) {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    {ps : List Param} (hg : GroundParams ps) :
    ∀ {env : Env} {vs : List Value}, MayHaveTypes O P env vs (param_types ps) →
      ArgsHaveTypes O P env vs (param_types ps) := by
  induction hg with
  | nil =>
    intro env vs h
    cases vs with
    | nil => exact .nil
    | cons v rest => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | @cons x A ps hA _ ih =>
    intro env vs h
    cases vs with
    | nil => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
    | cons v rest =>
      obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
      cases β
      · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
        simp only [Oracle.rhsWith, param_types]
        rw [hqa _ _ hβ.detA]; rfl
      · refine .cons hβ.detA (ih fun h2 => h (Oracle.DetA.step fun qa hqa => ?_))
        simp only [Oracle.rhsWith, param_types]
        rw [hqa _ _ h2, Bool.and_false]

/-- The values that aren't determined not to have the types of parameters of types of `Ground`
have them. -/
theorem paramsMayHaveTypes_grounds (hO : O.Sound) (hV : RespectsValues O) {ps : List Param}
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hg : GroundParams ps) : ∀ {env : Env} {vs : List Value}, ParamsMayHaveTypes O P env vs ps →
      ArgsHaveTypes O P env vs (param_types ps) := by
  induction hg with
  | nil =>
    intro env vs h
    cases vs with
    | nil => exact .nil
    | cons v rest => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | @cons x A ps hA hps ih =>
    intro env vs h
    cases vs with
    | nil => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
    | cons v rest =>
      obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
      cases β
      · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
        simp only [Oracle.rhsWith]
        rw [hqa _ _ hβ.detA]; rfl
      · refine .cons hβ.detA ((ih (env := env_bind env x v) fun h2 => h (Oracle.DetA.step fun qa hqa => ?_)).imp
          fun w B hB ht => hasType_of_bind hO hV ((hps.mem B hB).notFree x) ht)
        simp only [Oracle.rhsWith]
        rw [hqa _ _ h2, Bool.and_false]

/-- Values of the types of parameters of types of `Ground` have the types of the parameters. -/
theorem paramsHaveTypes_grounds (hO : O.Sound) (hV : RespectsValues O) {ps : List Param}
    (hg : GroundParams ps) : ∀ {env : Env} {vs : List Value},
      ArgsHaveTypes O P env vs (param_types ps) → ParamsHaveTypes O P env vs ps := by
  induction hg with
  | nil => intro env vs h; cases h; exact paramsHaveTypes_nil
  | @cons x A ps hA hps ih =>
    intro env vs h
    cases h with
    | cons hv hvs =>
      exact paramsHaveTypes_cons.mpr ⟨hv, ih (hvs.imp
        fun w B hB ht => hasType_bind hO hV ((hps.mem B hB).notFree x) ht)⟩

/-- A value keeps a type in an environment extended with bindings of variables that aren't free
in it. -/
theorem hasType_append (hO : O.Sound) (hV : RespectsValues O) {tys : List TypeBinding}
    {vars : List Binding} : ∀ {bs : List Binding} {r : Value} {A : Ty},
      (∀ y w, .Binding y w ∈ bs → NotFree y A) →
      (HasType O P (.Env tys (append_env bs vars)) r A ↔ HasType O P (.Env tys vars) r A)
  | [], _, _, _ => by simp only [append_env]
  | .Binding y w :: bs, r, A, h => by
    have ih := hasType_append hO hV (tys := tys) (vars := vars) (bs := bs) (r := r) (A := A)
      fun y' w' hm => h y' w' (List.mem_cons_of_mem _ hm)
    have hy := h y w List.mem_cons_self
    simp only [append_env]
    exact ⟨fun ht => ih.mp (hasType_of_bind hO hV (env := .Env tys (append_env bs vars)) hy ht),
      fun ht => hasType_bind hO hV (env := .Env tys (append_env bs vars)) hy (ih.mpr ht)⟩

/-- The environment that binds parameters of types of `Ground` to values of their types, in an
environment of `Γ`, is one of the context of the parameters and `Γ`. -/
theorem sat_append (hO : O.Sound) (hV : RespectsValues O) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} (hs : Sat O P Γ (.Env tys vars))
    {ps : List Param} (hg : GroundParams ps) :
    ∀ {vs : List Value} {bs : List Binding}, bind_all (param_ids ps) vs = .Ok bs →
      ArgsHaveTypes O P (.Env tys vars) vs (param_types ps) →
      Sat O P (paramsCtx ps ++ Γ) (.Env tys (append_env bs vars)) := by
  induction hg with
  | nil =>
    intro vs bs hbs _
    cases vs <;> simp [param_ids, bind_all] at hbs
    subst hbs; simpa [paramsCtx, append_env] using hs
  | @cons x A ps hA hps ih =>
    intro vs bs hbs hv
    simp only [param_ids] at hbs
    obtain ⟨v, vs', bs', rfl, rfl, hbs'⟩ := bind_all_cons_inv hbs
    cases hv with
    | cons hA' hrest =>
      refine ⟨.Env tys (append_env bs' vars), v, rfl, ih hbs' hrest, ?_⟩
      exact (hasType_append hO hV (bs := .Binding x v :: bs') fun y _ _ => hA.notFree y).mpr hA'

/-- An invariant that extensions keep holds of an environment extended with bindings. -/
theorem Prepends.append {I : Env → Prop} (hI : Prepends I) {tys : List TypeBinding}
    {vars : List Binding} (h : I (.Env tys vars)) : ∀ bs, I (.Env tys (append_env bs vars))
  | [] => h
  | .Binding y w :: bs => hI (.Env tys (append_env bs vars)) y w (Prepends.append hI h bs)

/-- The values `vs` have the shapes of the types `As`. -/
inductive ArgsHaveShapes (O : Oracle) (P : Program) (env : Env) : List Value → List Ty → Prop
  | nil : ArgsHaveShapes O P env [] []
  | cons {v vs A As} : HasShape O P env v A → ArgsHaveShapes O P env vs As →
      ArgsHaveShapes O P env (v :: vs) (A :: As)

/-- The values that aren't determined not to have the shapes of types of `Ground` have them. -/
theorem mayHaveShapes_grounds (hO : O.Sound) {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    {ps : List Param} (hg : GroundParams ps) :
    ∀ {env : Env} {vs : List Value}, MayHaveShapes O P env vs (param_types ps) →
      ArgsHaveShapes O P env vs (param_types ps) := by
  induction hg with
  | nil =>
    intro env vs h
    cases vs with
    | nil => exact .nil
    | cons v rest => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | @cons x A ps hA _ ih =>
    intro env vs h
    cases vs with
    | nil => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
    | cons v rest =>
      obtain ⟨β, hβ⟩ := hA.wf_shape hO hAd env v
      cases β
      · refine absurd (Oracle.DetA.step fun qa hqa => ?_) h
        simp only [Oracle.rhsWith, param_types]
        rw [hqa _ _ hβ.detA]; rfl
      · refine .cons hβ.detA (ih fun h2 => h (Oracle.DetA.step fun qa hqa => ?_))
        simp only [Oracle.rhsWith, param_types]
        rw [hqa _ _ h2, Bool.and_false]

theorem argsHaveTypes_of_shapes {env : Env} : ∀ {vs : List Value} {Ts : List Ty},
    (∀ T ∈ Ts, ShapeTyped O P T) → ArgsHaveShapes O P env vs Ts → ArgsHaveTypes O P env vs Ts
  | _, _, _, .nil => .nil
  | _, _, hs, .cons h1 h2 =>
    .cons (hs _ List.mem_cons_self env _ h1)
      (argsHaveTypes_of_shapes (fun T hT => hs T (List.mem_cons_of_mem _ hT)) h2)

/-- Pi introduction under a context, for parameters of types of `Ground` and a result type of
`Erasable`, whose values are values of its erasure. The result type may refer to the
parameters. -/
theorem semTyped_lams {WT : Program → Value → Prop} (hAd : O.Admissible WT P) (hO : O.Sound) (hV : RespectsValues O) {Φ Φ' : Env → Prop}
    {Γ : List (Id × Ty)} {ps : List Param} {B : Ty} {body : Expr} (hg : GroundParams ps)
    (hE : Erasable B)
    (hsA : ∀ A ∈ param_types ps, ShapeTyped O P A) (hsB : TypedShape O P (erase B))
    (hΦ : ∀ tys vars vs bs, Φ (.Env tys vars) → bind_all (param_ids ps) vs = .Ok bs →
      Φ' (.Env tys (append_env bs vars)))
    (hb : SemTypedIn O P Φ' (paramsCtx ps ++ Γ) body B)
    (hadm : LamAdmissible O P ps body (.PiType ps B)) :
    SemTypedIn O P Φ Γ (.Lambda ps body) (.PiType ps B) := by
  intro env hs hφ
  obtain ⟨tys, vars⟩ := env
  have body_reduces : ∀ vs bs, ArgsHaveTypes O P (.Env tys vars) vs (param_types ps) →
      bind_all (param_ids ps) vs = .Ok bs → Reduces O P (.Env tys (append_env bs vars)) body B :=
    fun vs bs hv hbs => hb _ (sat_append hO hV hs hg hbs hv) (hΦ tys vars vs bs hφ hbs)
  have hres : ∀ vs bs r, ArgsHaveTypes O P (.Env tys vars) vs (param_types ps) →
      bind_all (param_ids ps) vs = .Ok bs → EvalsH O P (.Env tys (append_env bs vars)) body r →
      HasType O P (.Env tys vars) r (erase B) := fun vs bs r hv hbs hr => by
    obtain ⟨r', hr', ht⟩ := body_reduces vs bs hv hbs
    rw [EvalsH.unique hO hr hr'.toH]
    exact (hasType_append hO hV fun y _ _ => notFree_erase y B).mp (hasType_ground hO hV hE hAd ht)
  -- the arguments of the parameter types have them in all environments
  have hargs : ∀ {vs}, ArgsHaveTypes O P (.Env [] vars) vs (param_types ps) →
      ArgsHaveTypes O P (.Env tys vars) vs (param_types ps) := fun h =>
    h.imp fun _ A hA ht => (hg.mem A hA).hasType_env hO hV ht
  refine reduces_lambda hO rfl ?_ (fun vs bs r hvs hbs hr => ?_) (fun vs bs r hvs hbs hr => ?_)
    (fun vs bs hvs hbs => ?_) (hadm _)
  · simp only [env_types]
    rw [hg.resolve_all hO, hg.resolve hO, erase_all_param_types]
  · rw [env_types, hg.resolve hO, hg.erase] at hvs
    rw [env_types, hE.resolve hO]
    exact hE.ground.hasType_env hO hV
      (hres vs bs r (hargs (mayHaveTypes_grounds hO (hAd := hAd) hg hvs)) hbs hr)
  · rw [env_types, hg.resolve hO, hg.erase] at hvs
    rw [env_types, hE.resolve hO]
    exact hE.ground.hasShape_env hO hV (hsB _ r (hres vs bs r (hargs (argsHaveTypes_of_shapes hsA
      (mayHaveShapes_grounds hO (hAd := hAd) hg hvs))) hbs hr))
  · exact body_reduces vs bs (paramsMayHaveTypes_grounds (hAd := hAd) hO hV hg hvs) hbs

/-- Pi elimination under a context, for a function of parameters of types of `Ground` whose
result type doesn't refer to them. -/
theorem semTyped_apps (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {ps : List Param} {B : Ty} {f : Expr} {args : List Expr}
    (hg : GroundParams ps) (hx : ∀ x ∈ param_ids ps, NotFree x B)
    (hf : SemTypedIn O P Φ Γ f (.PiType ps B)) (hl : args.length = ps.length)
    (ha : ∀ a A, (a, A) ∈ args.zip (param_types ps) → SemTypedIn O P Φ Γ a A) :
    SemTypedIn O P Φ Γ (.Application f args) B := by
  intro env hs hφ
  obtain ⟨fv, hfv, hpi⟩ := hf env hs hφ
  obtain ⟨vs, hvs, hts⟩ := reduces_args hO (hl.trans (param_types_length ps).symm)
    fun a A h => ha a A h env hs hφ
  exact reduces_app_weak hO hV hT hx hfv hpi hvs (paramsHaveTypes_grounds hO hV hg hts)

end

end Stainless.Typing
