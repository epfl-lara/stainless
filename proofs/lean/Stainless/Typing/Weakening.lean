/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic
import Stainless.Equivalent

/-!
# Weakening

A type means the same in two environments that bind its free variables to the same values
(`hasType_agree`), where the oracle answers alike on equivalent values at matching types
(`Oracle.Respects`). So binding a variable that isn't free in a type keeps its meaning
(`hasType_bind`, `hasType_append`), and the rules for `let` and application give the type of the
result in the environment of the expression, when the type doesn't refer to the variables that
they bind (`reduces_let_weak`, `hasType_app_weak`, `reduces_app_weak`).

The free variables of a type are those that matching it with itself pairs (`NotFree`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The variable `x` is not free in the type `T`. -/
def NotFree (x : Id) (T : Ty) : Prop := ∀ ps, pair_type [] T T = some ps → IdPair.IdPair x x ∉ ps

section
variable {O : Oracle} {P : Program}

/-- A type means the same in environments that bind its free variables to the same values. -/
theorem hasType_agree (hR : O.Respects) {tys : List TypeBinding} {vars vars2 : List Binding}
    {v : Value} {T : Ty}
    (h : ∀ ps y, pair_type [] T T = some ps → IdPair.IdPair y y ∈ ps →
      lookup_var vars y = lookup_var vars2 y) :
    HasType O P (.Env tys vars) v T ↔ HasType O P (.Env tys vars2) v T := by
  have hr := hR.has_type P (.Env tys vars) "" v T (.Env tys vars2) "" v T
  obtain ⟨ps, hps, dps⟩ := refl_type Diag.nil T
  have hc : equiv_value (.ClosureV [.Param "" T] .UnitLiteral (.Env tys vars))
      (.ClosureV [.Param "" T] .UnitLiteral (.Env tys vars2)) = true := by
    unfold equiv_value
    have hu : pair_expr (bind_pairs [.Param "" T] [.Param "" T] []) .UnitLiteral .UnitLiteral =
        some [] := by
      unfold pair_expr; rfl
    have hp : pair_params [] [.Param "" T] [.Param "" T] = some ps := by
      simp only [pair_params, hps]; simp [join_pairs]
    simp only [hu, hp, join_some_some, decide_true, Bool.true_and, List.append_nil]
    rw [captures_iff]
    intro x y hm
    have hxy := dps x y hm
    subst hxy
    rw [lookup_eq, ← h ps x hps hm]
    cases hl : lookup_var vars x
    · simp [lk, eqv_refl]
    · simp [lk]
    · exact absurd hl (lookup_not_oof _ _)
  simp only [respects_has_type, eqv_refl, hc, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hr
  unfold HasType
  rw [hr]

theorem lookup_cons_ne {x y : Id} {w : Value} {vars : List Binding} (h : y ≠ x) :
    lookup_var (.Binding x w :: vars) y = lookup_var vars y := by
  simp [lookup_var, h]

/-- Binding a variable that isn't free in a type keeps its meaning. -/
theorem hasType_bind (hR : O.Respects) {env : Env} {x : Id} {w v : Value} {T : Ty}
    (hx : NotFree x T) : HasType O P (env_bind env x w) v T ↔ HasType O P env v T := by
  cases env with
  | Env tys vars =>
    refine hasType_agree hR fun ps y hps hm => lookup_cons_ne ?_
    rintro rfl
    exact hx ps hps hm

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

/-- Binding parameters that aren't free in a type keeps its meaning. -/
theorem hasType_append (hR : O.Respects) {env : Env} {ids : List Id} {vs : List Value}
    {bs : List Binding} {v : Value} {T : Ty} (hbs : bind_all ids vs = .Ok bs)
    (hx : ∀ x ∈ ids, NotFree x T) :
    HasType O P (.Env (env_types env) (append_env bs (env_vars env))) v T ↔ HasType O P env v T := by
  cases env with
  | Env tys vars =>
    refine hasType_agree hR fun ps y hps hm => bind_all_ids hbs vars y ?_
    intro hy
    exact hx y hy ps hps hm

/-- `let`, when the body's type doesn't refer to the variable: SystemFR's rule. -/
theorem reduces_let_weak (hO : O.Sound) (hR : O.Respects) {env : Env} {x : Id}
    {value body : Expr} {A B : Ty} (hx : NotFree x B)
    (hv : Reduces O P env value A)
    (hb : ∀ a, Evals O P env value a → HasType O P env a A →
      Reduces O P (env_bind env x a) body B) :
    Reduces O P env (.Let x value body) B := by
  obtain ⟨a, r, hr, hB⟩ := reduces_let hO hv hb
  exact ⟨r, hr, (hasType_bind hR hx).mp hB⟩

/-- Pi elimination with partial function types, when the result type doesn't refer to the
parameters. -/
theorem hasType_app_weak (hO : O.Sound) (hW : Founded O) (hR : O.Respects) {env : Env} {callee : Expr}
    {args : List Expr} {f r : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hx : ∀ x ∈ param_ids ps, NotFree x to)
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps)
    (hr : Evals O P env (.Application callee args) r) : HasType O P env r to := by
  obtain ⟨bs, hbs, ht⟩ := hasType_app hO hW hf hpi hargs hvs hr
  exact (hasType_append hR hbs hx).mp ht

/-- Pi elimination with total function types, when the result type doesn't refer to the
parameters: SystemFR's rule for non-dependent function types. -/
theorem reduces_app_weak (hO : O.Sound) (hW : Founded O) (hR : O.Respects) (hT : Total P) {env : Env}
    {callee : Expr} {args : List Expr} {f : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hx : ∀ x ∈ param_ids ps, NotFree x to)
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps) :
    Reduces O P env (.Application callee args) to := by
  obtain ⟨bs, r, hbs, hr, ht⟩ := reduces_app hO hW hT hf hpi hargs hvs
  exact ⟨r, hr, (hasType_append hR hbs hx).mp ht⟩

end

end Stainless.Typing
