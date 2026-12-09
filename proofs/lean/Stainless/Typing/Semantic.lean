/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Mono

/-!
# Semantic typing over Stainless's semantics

What it means for a value, and for an expression, to have one of Stainless's types, relative to
a sound oracle (`Oracle.Sound`), whose `has_type` gives the meaning of the types
(`proofs/semantics.md`). As in SystemFR, an expression has a type when it evaluates, with some
fuel, to a value of that type (`Reduces`), so typing includes termination, and a typing rule is
a lemma that preserves this meaning.

- `HasType`, `Evals`, `Reduces`, `Holds` and `Subtype` are the semantic judgments in an
  environment; `Sat Γ env` says that `env` binds the variables of the context `Γ` to values of
  their types, and `SemTyped Γ e T` is the open judgment.
- The meaning of refinement and Pi types, as propositions (`hasType_refinement`, `hasType_pi`).
  The oracle's equations hold of the well-founded questions, those whose definitions determine
  their answers, and these theorems assume that every question is (`Founded`).
- The first rules: variables, `let`, `if`, `assume`, subsumption, refinements, and the
  introduction and elimination of Pi types (`hasType_lambda`, `reduces_lambda`, `hasType_app`,
  `reduces_app`).

A program's function types are partial or total (Inox's `function-types`). Under both, a closure
has a Pi type when every call that returns returns a value of the result type (`PiPartial`).
Under `TotalFunctions` (`Total`, Inox's `--assume-checked`), it must also return on all values of
the parameter types (`PiTerminates`), as in SystemFR. So Pi elimination holds with SystemFR's
statement under total function types (`reduces_app`), and under partial ones it takes the
termination of the application as a premise (`hasType_app`).
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable (O : Oracle) (P : Program)

/-- The value `v` has type `T` in the environment `env`. -/
def HasType (env : Env) (v : Value) (T : Ty) : Prop := O.has_type P env v T = true

/-- The values `vs` have the types of the parameters `ps`, each bound for the next ones. -/
def ParamsHaveTypes (env : Env) (vs : List Value) (ps : List Param) : Prop :=
  O.params_have_types P env vs ps = true

/-- The values `vs` have the types `ts`. -/
def HaveTypes (env : Env) (vs : List Value) (ts : List Ty) : Prop := O.have_types P env vs ts = true

/-- `e` evaluates to `v` with some fuel. -/
def Evals (env : Env) (e : Expr) (v : Value) : Prop := ∃ fuel, eval O P fuel env e = .Ok v

/-- The expressions `es` evaluate to `vs` with some fuel. -/
def EvalsList (env : Env) (es : List Expr) (vs : List Value) : Prop :=
  ∃ fuel, eval_list O P fuel env es = .Ok vs

/-- `e` evaluates to a value of type `T`: SystemFR's `[ρ ⊨ t : T]`. -/
def Reduces (env : Env) (e : Expr) (T : Ty) : Prop :=
  ∃ v, Evals O P env e v ∧ HasType O P env v T

/-- The predicate `p` holds: it evaluates to `true`, or to a proposition that holds (Inox's
`holds`). -/
def Holds (env : Env) (p : Expr) : Prop := ∃ v, Evals O P env p v ∧ value_holds O P v = true

/-- Every value of `T` is a value of `U`, in `env`. -/
def Subtype (env : Env) (T U : Ty) : Prop := ∀ v, HasType O P env v T → HasType O P env v U

/-- `env` binds the variables of `Γ`, most recent first, to values of their types. A type is
interpreted in the environment that binds its variable, which also binds the earlier ones. -/
def Sat : List (Id × Ty) → Env → Prop
  | [], _ => True
  | (x, T) :: Γ, env =>
    ∃ env' v, env = env_bind env' x v ∧ Sat Γ env' ∧ HasType O P env v T

/-- The open typing judgment: in every environment of `Γ`, `e` evaluates to a value of `T`. -/
def SemTyped (Γ : List (Id × Ty)) (e : Expr) (T : Ty) : Prop :=
  ∀ env, Sat O P Γ env → Reduces O P env e T

/-- The program's function types are total (`TotalFunctions`, Inox's `--assume-checked`). -/
def Total : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .TotalFunctions

/-- Whenever the closure `f` returns on values of the parameter types, it returns a value of the
result type, both at the erased types and at the dependent ones. -/
def PiPartial (env : Env) (f : Value) (ps : List Param) (to : Ty) : Prop :=
  ∀ vs fuel r bs, bind_all (param_ids ps) vs = .Ok bs → apply O P fuel f vs = .Ok r →
    (HaveTypes O P env vs (erase_params ps) → HasType O P env r (erase to)) ∧
    (ParamsHaveTypes O P env vs ps →
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to)

/-- The closure `f` returns on all values of the parameter types. -/
def PiTerminates (env : Env) (f : Value) (ps : List Param) : Prop :=
  ∀ vs, ParamsHaveTypes O P env vs ps → ∃ fuel r, apply O P fuel f vs = .Ok r

end

section
variable {O : Oracle} {P : Program}

/-! ## Evaluation with some fuel -/

theorem eval_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {v : Value}
    (h : eval O P n env e = .Ok v) : eval O P m env e = .Ok v :=
  (eval_mono_all hO hnm e env).ok h

theorem eval_list_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr}
    {vs : List Value} (h : eval_list O P n env es = .Ok vs) : eval_list O P m env es = .Ok vs :=
  (le_eval_list fun a _ => eval_mono_all hO hnm a env).ok h

theorem apply_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {f : Value} {vs : List Value}
    {v : Value} (h : apply O P n f vs = .Ok v) : apply O P m f vs = .Ok v :=
  (apply_mono_all hO hnm f vs).ok h

/-- An expression evaluates to at most one value, whatever fuel finds it. -/
theorem Evals.unique (hO : O.Sound) {env : Env} {e : Expr} {v w : Value}
    (hv : Evals O P env e v) (hw : Evals O P env e w) : v = w := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  have h1 := eval_mono hO (Int.le_max_left n m) hn
  have h2 := eval_mono hO (Int.le_max_right n m) hm
  rw [h1] at h2; cases h2; rfl

theorem eval_bool_ok {fuel : Int} {env : Env} {e : Expr} {b : Bool} :
    eval_bool O P fuel env e = .Ok b ↔ eval O P fuel env e = .Ok (.BoolV b) := by
  rw [eval_bool]
  constructor
  · intro h
    split at h
    · rename_i v hv; split at h <;> first | (cases h; rw [hv]) | cases h
    · cases h
    · cases h
  · intro h; rw [h]

/-! ## The meaning of types, as propositions -/

/-- The questions of types and truth are well-founded: their definitions determine their
answers. The oracle's equations hold of such questions only, and the theorems below assume it
of all of them. -/
def Founded (O : Oracle) : Prop := ∀ q, O.WF q


theorem hasType_refinement (hO : O.Sound) (hW : Founded O) {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr} :
    HasType O P env v (.RefinementType x u p) ↔
      HasType O P env v u ∧ Holds O P (env_bind env x v) p := by
  simp only [HasType, Holds, Evals]
  rw [hO.has_type _ _ _ _ (hW _)]
  dsimp only
  simp only [hO.holds _ _ _ (hW _), Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, fuel, v', h2, h3⟩; exact ⟨h1, v', ⟨fuel, h2⟩, h3⟩
  · rintro ⟨h1, v', ⟨fuel, h2⟩, h3⟩; exact ⟨h1, fuel, v', h2, h3⟩

theorem piPartial_iff (hO : O.Sound) (hW : Founded O) {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    O.pi_has_type P env f ps to = true ↔ PiPartial O P env f ps to := by
  simp only [PiPartial, HasType, ParamsHaveTypes, HaveTypes, hO.pi_has_type _ _ _ _ _ (hW _)]
  simp only [decide_eq_true_eq]
  refine forall_congr' fun vs => forall_congr' fun fuel => forall_congr' fun r =>
    forall_congr' fun bs => ?_
  by_cases h1 : bind_all (param_ids ps) vs = .Ok bs <;>
    by_cases h2 : apply O P fuel f vs = .Ok r <;> simp [h1, h2] <;>
    cases O.have_types P env vs (erase_params ps) <;> cases O.params_have_types P env vs ps <;>
    simp

theorem piTerminates_iff (hO : O.Sound) (hW : Founded O) {env : Env} {f : Value} {ps : List Param} :
    O.pi_terminates P env f ps = true ↔ (Total P → PiTerminates O P env f ps) := by
  rw [hO.pi_terminates _ _ _ _ (hW _)]
  cases P with
  | Program _ _ _ _ _ ft =>
    cases ft <;> simp only [Total, PiTerminates, ParamsHaveTypes] <;> simp
    refine forall_congr' fun vs => ?_
    cases O.params_have_types (.Program _ _ _ _ _ .TotalFunctions) env vs ps <;> simp

/-- A Pi type is a partial-correctness statement: whenever the closure returns, its result has
the result type. When the program's function types are total, the closure also returns on all
values of the parameter types. -/
theorem hasType_pi (hO : O.Sound) (hW : Founded O) {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    HasType O P env f (.PiType ps to) ↔
      ∃ params body cenv, f = .ClosureV params body cenv ∧
        erase_all (param_types params) = erase_params ps ∧
        PiPartial O P env f ps to ∧ (Total P → PiTerminates O P env f ps) := by
  rw [← piPartial_iff hO hW, ← piTerminates_iff hO hW]
  simp only [HasType]
  rw [hO.has_type _ _ _ _ (hW _)]
  dsimp only
  cases f <;> simp [and_assoc]

/-- Values that have the types of parameters can be bound to their names. -/
theorem bind_all_ok (hO : O.Sound) (hW : Founded O) {env : Env} {vs : List Value} {ps : List Param}
    (h : ParamsHaveTypes O P env vs ps) : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
  induction vs generalizing env ps with
  | nil =>
    simp only [ParamsHaveTypes] at h; rw [hO.params_have_types _ _ _ _ (hW _)] at h
    cases ps with
    | nil => exact ⟨[], by simp [param_ids, bind_all]⟩
    | cons _ _ => simp at h
  | cons v rest ih =>
    simp only [ParamsHaveTypes] at h; rw [hO.params_have_types _ _ _ _ (hW _)] at h
    cases ps with
    | nil => simp at h
    | cons p more =>
      obtain ⟨x, t⟩ := p
      simp only [Bool.and_eq_true] at h
      obtain ⟨bs, hbs⟩ := ih (env := env_bind env x v) (ps := more) h.2
      exact ⟨.Binding x v :: bs, by simp [param_ids, bind_all, hbs]⟩

/-! ## Rules -/

theorem reduces_sub {env : Env} {e : Expr} {T U : Ty} (h : Reduces O P env e T)
    (hs : Subtype O P env T U) : Reduces O P env e U := by
  obtain ⟨v, hv, ht⟩ := h
  exact ⟨v, hv, hs v ht⟩

theorem evals_var {env : Env} {x : Id} {v : Value} :
    Evals O P (env_bind env x v) (.Variable x) v := by
  refine ⟨0, ?_⟩
  cases env
  simp [eval, env_bind, env_vars, lookup_var]

/-- The variable bound last has its type. -/
theorem semTyped_var_head {Γ : List (Id × Ty)} {x : Id} {T : Ty} :
    SemTyped O P ((x, T) :: Γ) (.Variable x) T := by
  intro env ⟨env', v, he, _, ht⟩
  subst he
  exact ⟨v, evals_var, ht⟩

theorem evals_let (hO : O.Sound) {env : Env} {x : Id} {value body : Expr} {a r : Value}
    (ha : Evals O P env value a) (hr : Evals O P (env_bind env x a) body r) :
    Evals O P env (.Let x value body) r := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hr
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn]
  exact eval_mono hO (Int.le_max_right n m) hm

/-- `let`: the body's type is interpreted where the variable is bound. -/
theorem reduces_let (hO : O.Sound) {env : Env} {x : Id} {value body : Expr} {A B : Ty}
    (hv : Reduces O P env value A)
    (hb : ∀ a, Evals O P env value a → HasType O P env a A →
      Reduces O P (env_bind env x a) body B) :
    ∃ a r, Evals O P env (.Let x value body) r ∧ HasType O P (env_bind env x a) r B := by
  obtain ⟨a, ha, hA⟩ := hv
  obtain ⟨r, hr, hB⟩ := hb a ha hA
  exact ⟨a, r, evals_let hO ha hr, hB⟩

theorem evals_if (hO : O.Sound) {env : Env} {c t e : Expr} {b : Bool} {r : Value}
    (hc : Evals O P env c (.BoolV b)) (hr : Evals O P env (if b then t else e) r) :
    Evals O P env (.IfExpr c t e) r := by
  obtain ⟨n, hn⟩ := hc
  obtain ⟨m, hm⟩ := hr
  refine ⟨max n m, ?_⟩
  rw [eval, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  cases b <;> simpa using eval_mono hO (Int.le_max_right n m) hm

/-- `if`: each branch is typed where the condition has the value that selects it. -/
theorem reduces_if (hO : O.Sound) {env : Env} {c t e : Expr} {T : Ty}
    (hc : ∃ b, Evals O P env c (.BoolV b))
    (ht : Evals O P env c (.BoolV true) → Reduces O P env t T)
    (he : Evals O P env c (.BoolV false) → Reduces O P env e T) :
    Reduces O P env (.IfExpr c t e) T := by
  obtain ⟨b, hb⟩ := hc
  cases b
  · obtain ⟨r, hr, hT⟩ := he hb
    exact ⟨r, evals_if hO hb (by simpa using hr), hT⟩
  · obtain ⟨r, hr, hT⟩ := ht hb
    exact ⟨r, evals_if hO hb (by simpa using hr), hT⟩

theorem evals_assume (hO : O.Sound) {env : Env} {p body : Expr} {r : Value}
    (hp : Evals O P env p (.BoolV true)) (hr : Evals O P env body r) :
    Evals O P env (.Assume p body) r := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hr
  refine ⟨max n m, ?_⟩
  rw [eval, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  simpa using eval_mono hO (Int.le_max_right n m) hm

/-- `assume`: the body is typed where the assumption is true, and the whole is typed only where
it is (a violated assumption gets stuck). A Boolean `assume` gets stuck on a proposition, which
`PropAssume` assumes instead. -/
theorem reduces_assume (hO : O.Sound) {env : Env} {p body : Expr} {T : Ty}
    (hp : Evals O P env p (.BoolV true))
    (hb : Evals O P env p (.BoolV true) → Reduces O P env body T) :
    Reduces O P env (.Assume p body) T := by
  obtain ⟨r, hr, hT⟩ := hb hp
  exact ⟨r, evals_assume hO hp hr, hT⟩

/-- Refinement introduction: a value of `u` that satisfies the predicate. -/
theorem reduces_refine (hO : O.Sound) (hW : Founded O) {env : Env} {e : Expr} {x : Id} {u : Ty} {p : Expr}
    (he : Reduces O P env e u) (hp : ∀ v, Evals O P env e v → Holds O P (env_bind env x v) p) :
    Reduces O P env e (.RefinementType x u p) := by
  obtain ⟨v, hv, hu⟩ := he
  exact ⟨v, hv, (hasType_refinement hO hW).mpr ⟨hu, hp v hv⟩⟩

/-- Refinement elimination: a refinement type is a subtype of its base type. -/
theorem subtype_refinement (hO : O.Sound) (hW : Founded O) {env : Env} {x : Id} {u : Ty} {p : Expr} :
    Subtype O P env (.RefinementType x u p) u :=
  fun _ h => ((hasType_refinement hO hW).mp h).1

/-- A closure that returns has run its body in its environment extended with the arguments. -/
theorem evals_of_apply {params : List Param} {body : Expr} {env : Env} {vs : List Value}
    {bs : List Binding} {fuel : Int} {r : Value} (hbs : bind_all (param_ids params) vs = .Ok bs)
    (h : apply O P fuel (.ClosureV params body env) vs = .Ok r) :
    Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r := by
  cases env with
  | Env tys vars =>
    simp only [apply, hbs] at h
    split at h
    · cases h
    · exact ⟨_, h⟩

/-- A closure whose body returns on all values of the parameter types terminates. -/
theorem piTerminates_closure (hO : O.Sound) (hW : Founded O) {env : Env} {params ps : List Param} {body : Expr}
    (hids : param_ids params = param_ids ps)
    (hterm : ∀ vs bs, ParamsHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      ∃ r, Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r) :
    PiTerminates O P env (.ClosureV params body env) ps := by
  intro vs hvs
  obtain ⟨bs, hbs⟩ := bind_all_ok hO hW hvs
  obtain ⟨r, n, hn⟩ := hterm vs bs hvs hbs
  refine ⟨max n 0 + 1, r, ?_⟩
  cases env with
  | Env tys vars =>
    simp only [env_types, env_vars] at hn
    rw [apply, dite_eq_right_of_eq_false (eq_false (by omega)), hids, hbs]
    simpa using eval_mono hO (by omega) hn

/-- Pi introduction: a lambda whose body, whenever it returns, returns a value of the result
type. The lambda's parameters and the type's are named alike, so that the body's environment
is the one that interprets the result type. When the program's function types are partial,
the body need not terminate; when they are total, it must, on the parameter types. -/
theorem hasType_lambda (hO : O.Sound) (hW : Founded O) {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (param_types params) = erase_params ps)
    (herased : ∀ vs bs r, HaveTypes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P env r (erase to))
    (hb : ∀ vs bs r, ParamsHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to)
    (hterm : Total P → ∀ vs bs, ParamsHaveTypes O P env vs ps →
      bind_all (param_ids ps) vs = .Ok bs →
      ∃ r, Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r) :
    HasType O P env (.ClosureV params body env) (.PiType ps to) := by
  refine (hasType_pi hO hW).mpr ⟨params, body, env, rfl, herase, fun vs fuel r bs hbs hr => ?_,
    fun hT => piTerminates_closure hO hW hids (hterm hT)⟩
  have hev := evals_of_apply (hids ▸ hbs) hr
  exact ⟨fun h => herased vs bs r h hbs hev, fun h => hb vs bs r h hbs hev⟩

theorem reduces_lambda (hO : O.Sound) (hW : Founded O) {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (param_types params) = erase_params ps)
    (herased : ∀ vs bs r, HaveTypes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P env r (erase to))
    (hb : ∀ vs bs r, ParamsHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to)
    (hterm : Total P → ∀ vs bs, ParamsHaveTypes O P env vs ps →
      bind_all (param_ids ps) vs = .Ok bs →
      ∃ r, Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r) :
    Reduces O P env (.Lambda params body) (.PiType ps to) :=
  ⟨.ClosureV params body env, ⟨0, by rw [eval]⟩, hasType_lambda hO hW hids herase herased hb hterm⟩

/-- An application that returns has applied the callee's value to the arguments' values. -/
theorem evals_app_inv (hO : O.Sound) {env : Env} {callee : Expr} {args : List Expr} {f r : Value}
    {vs : List Value} (hf : Evals O P env callee f) (hargs : EvalsList O P env args vs)
    (h : Evals O P env (.Application callee args) r) : ∃ fuel, apply O P fuel f vs = .Ok r := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hargs
  obtain ⟨k, hk⟩ := h
  refine ⟨max (max n m) k, ?_⟩
  have hk' := eval_mono hO (Int.le_max_right (max n m) k) hk
  rw [eval, eval_mono hO (by omega) hn] at hk'
  dsimp only at hk'
  rwa [eval_list_mono hO (by omega) hm] at hk'

/-- Pi elimination: when an application of a function of a Pi type to arguments of its parameter
types returns, its value has the result type, interpreted where the parameters are bound to the
arguments. With partial function types, the application returning is a hypothesis. -/
theorem hasType_app (hO : O.Sound) (hW : Founded O) {env : Env} {callee : Expr} {args : List Expr} {f r : Value}
    {vs : List Value} {ps : List Param} {to : Ty}
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps)
    (hr : Evals O P env (.Application callee args) r) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to := by
  obtain ⟨_, _, _, _, _, hall, _⟩ := (hasType_pi hO hW).mp hpi
  obtain ⟨bs, hbs⟩ := bind_all_ok hO hW hvs
  obtain ⟨k, hk⟩ := evals_app_inv hO hf hargs hr
  exact ⟨bs, hbs, (hall vs k r bs hbs hk).2 hvs⟩

/-- Pi elimination with total function types: SystemFR's rule. Applying a function of a Pi type
to arguments of its parameter types returns a value of the result type, interpreted where the
parameters are bound to the arguments. -/
theorem reduces_app (hO : O.Sound) (hW : Founded O) (hT : Total P) {env : Env} {callee : Expr} {args : List Expr}
    {f : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps) :
    ∃ bs r, bind_all (param_ids ps) vs = .Ok bs ∧ Evals O P env (.Application callee args) r ∧
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to := by
  obtain ⟨_, _, _, _, _, hall, hterm⟩ := (hasType_pi hO hW).mp hpi
  obtain ⟨bs, hbs⟩ := bind_all_ok hO hW hvs
  obtain ⟨k, r, hk⟩ := hterm hT vs hvs
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hargs
  refine ⟨bs, r, hbs, ⟨max (max n m) k, ?_⟩, (hall vs k r bs hbs hk).2 hvs⟩
  rw [eval, eval_mono hO (by omega) hn]
  dsimp only
  rw [eval_list_mono hO (by omega) hm]
  exact apply_mono hO (by omega) hk

end

end Stainless.Typing
