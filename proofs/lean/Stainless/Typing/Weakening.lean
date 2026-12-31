/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic
import Stainless.Respects

/-!
# Weakening

A value of a type has it in every environment that binds the type's free variables to the same
values (`hasType_agree`): the two typings are equivalent questions, and what the semantics
determines of a question, it determines of every equivalent one (`det_respects`), where the
oracle's answers on values respect equivalence (`RespectsValues`). So a value keeps its type
without the binding of a variable that isn't free in the type (`hasType_of_bind`,
`hasType_of_append`), and the rules for `let` and application give the type of the result in the
environment of the expression, when the type doesn't refer to the variables that they bind:
`reduces_let_weak`, `reduces_app_weak`. A type also has the values of the types that it matches
up to the names of variables (`hasType_match`), which gives the rule of dependent application
(`reduces_app_match`).

The free variables of a type are those that matching it with itself pairs (`NotFree`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The variable `x` is not free in the type `T`. -/
def NotFree (x : Id) (T : Ty) : Prop :=
  ∀ tys ps, pair_type tys tys [] T T = some ps → IdPair.IdPair x x ∉ ps

section
variable {O : Oracle} {P : Program}

/-- A value keeps its type in an environment that binds the type's free variables to the same
values. -/
theorem hasType_agree (hO : O.Sound) (hV : RespectsValues O) {tys : List TypeBinding}
    {vars vars2 : List Binding} {v : Value} {T : Ty}
    (h : ∀ ps y, pair_type tys tys [] T T = some ps → IdPair.IdPair y y ∈ ps →
      lookup_var vars y = lookup_var vars2 y)
    (ht : HasType O P (.Env tys vars) v T) : HasType O P (.Env tys vars2) v T := by
  obtain ⟨ps, hps, dps⟩ := refl_type (TEq.self tys) Diag.nil T
  refine det_respects hO hV ht (q' := .has_type P (.Env tys vars2) v T)
    ⟨rfl, eqv_refl v, [], ps, hps, Rel.of_captures ((captures_iff _ _ _).2 ?_)⟩
  intro x y hm
  have hxy := dps x y hm
  subst hxy
  rw [lookup_eq, ← h ps x hps hm]
  cases hl : lookup_var vars x
  · simp [lk, eqv_refl]
  · simp [lk]
  · exact absurd hl (lookup_not_oof _ _)

theorem lookup_cons_ne {x y : Id} {w : Value} {vars : List Binding} (h : y ≠ x) :
    lookup_var (.Binding x w :: vars) y = lookup_var vars y := by
  simp [lookup_var, h]

/-- A value keeps its type without the binding of a variable that isn't free in the type. -/
theorem hasType_of_bind (hO : O.Sound) (hV : RespectsValues O) {env : Env} {x : Id} {w v : Value}
    {T : Ty} (hx : NotFree x T)
    (ht : HasType O P (env_bind env x w) v T) : HasType O P env v T := by
  cases env with
  | Env tys vars =>
    refine hasType_agree hO hV (fun ps y hps hm => lookup_cons_ne ?_) ht
    rintro rfl
    exact hx _ ps hps hm

/-- A value keeps its type under the binding of a variable that isn't free in the type. -/
theorem hasType_bind (hO : O.Sound) (hV : RespectsValues O) {env : Env} {x : Id} {w v : Value} {T : Ty}
    (hx : NotFree x T) (ht : HasType O P env v T) : HasType O P (env_bind env x w) v T := by
  cases env with
  | Env tys vars =>
    refine hasType_agree hO hV (fun ps y hps hm => (lookup_cons_ne ?_).symm) ht
    rintro rfl
    exact hx _ ps hps hm

theorem bind_all_ids : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ (vars : List Binding) (y : Id), y ∉ ids →
      lookup_var (append_env bs vars) y = lookup_var vars y
  | [], [], bs, h, vars, y, _ => by
    simp only [bind_all, Result.Ok.injEq] at h; subst h; rfl
  | [], _ :: _, _, h, _, _, _ => by simp [bind_all] at h
  | _ :: _, [], _, h, _, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, vars, y, hy => by
    simp only [bind_all] at h
    split at h
    · rename_i rest hrest
      simp only [Result.Ok.injEq] at h
      subst h
      simp only [append_env]
      rw [lookup_cons_ne (fun e => hy (by subst e; exact List.mem_cons_self)),
        bind_all_ids hrest vars y (fun hm => hy (List.mem_cons_of_mem _ hm))]
    · cases h
    · cases h

/-- A value keeps its type without the bindings of parameters that aren't free in the type. -/
theorem hasType_of_append (hO : O.Sound) (hV : RespectsValues O) {env : Env} {ids : List Id}
    {vs : List Value}
    {bs : List Binding} {v : Value} {T : Ty} (hbs : bind_all ids vs = .Ok bs)
    (hx : ∀ x ∈ ids, NotFree x T)
    (ht : HasType O P (.Env (env_types env) (append_env bs (env_vars env))) v T) :
    HasType O P env v T := by
  cases env with
  | Env tys vars =>
    refine hasType_agree hO hV (fun ps y hps hm => bind_all_ids hbs vars y ?_) ht
    intro hy
    exact hx y hy _ ps hps hm

/-- `let`, when the body's type doesn't refer to the variable: SystemFR's rule. -/
theorem reduces_let_weak (hO : O.Sound) (hV : RespectsValues O) {env : Env} {x : Id}
    {value body : Expr} {A B : Ty} (hx : NotFree x B)
    (hv : Reduces O P env value A)
    (hb : ∀ a, Evals O P env value a → HasType O P env a A →
      Reduces O P (env_bind env x a) body B) :
    Reduces O P env (.Let x value body) B := by
  obtain ⟨a, r, hr, hB⟩ := reduces_let hO hv hb
  exact ⟨r, hr, hasType_of_bind hO hV hx hB⟩

/-- Pi elimination, when the result type doesn't refer to the
parameters: SystemFR's rule for non-dependent function types. -/
theorem reduces_app_weak (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {env : Env}
    {callee : Expr} {args : List Expr} {f : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hx : ∀ x ∈ param_ids ps, NotFree x to)
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps) :
    Reduces O P env (.Application callee args) to := by
  obtain ⟨bs, r, hbs, hr, ht⟩ := reduces_app hO hV hT hf hpi hargs hvs
  exact ⟨r, hr, hasType_of_append hO hV hbs hx ht⟩

/-! ## Renaming

SystemFR substitutes the argument for the parameter in the result type of an application. The
types of the semantics are read in an environment, so the substitution of a variable is a
renaming: a type has the values of a type that it matches up to the names of variables, where
the two environments give equivalent values to the variables that the match pairs (`GT`). An
argument that isn't a variable is bound by a `let` first. -/

/-- A value of a type has the types that match it, in the environments that give equivalent
values to the variables that the match pairs. -/
theorem hasType_match (hO : O.Sound) (hV : RespectsValues O) {tys : List TypeBinding}
    {vars vars2 : List Binding} {v : Value} {T U : Ty} (h : GT tys tys vars vars2 T U)
    (ht : HasType O P (.Env tys vars) v T) : HasType O P (.Env tys vars2) v U :=
  det_respects hO hV ht (q' := .has_type P (.Env tys vars2) v U) ⟨rfl, eqv_refl v, h⟩

/-- Pi elimination, SystemFR's rule for dependent function types: the result has the type that
matches the result type, with the parameters read as the arguments. -/
theorem reduces_app_match (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {tys : List TypeBinding} {vars : List Binding} {callee : Expr} {args : List Expr} {f : Value}
    {vs : List Value} {ps : List Param} {to to' : Ty}
    (hf : Evals O P (.Env tys vars) callee f)
    (hpi : HasType O P (.Env tys vars) f (.PiType ps to))
    (hargs : EvalsList O P (.Env tys vars) args vs)
    (hvs : ParamsHaveTypes O P (.Env tys vars) vs ps)
    (hto : ∀ bs, bind_all (param_ids ps) vs = .Ok bs → GT tys tys (append_env bs vars) vars to to') :
    Reduces O P (.Env tys vars) (.Application callee args) to' := by
  obtain ⟨bs, r, hbs, hr, ht⟩ := reduces_app hO hV hT hf hpi hargs hvs
  exact ⟨r, hr, hasType_match hO hV (hto bs hbs) ht⟩

end

end Stainless.Typing
