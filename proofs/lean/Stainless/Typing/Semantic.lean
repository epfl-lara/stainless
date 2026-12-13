/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Mono
import Stainless.Founded
import Stainless.Local

/-!
# Semantic typing over Stainless's semantics

What it means for a value, and for an expression, to have one of Stainless's types
(`proofs/semantics.md`). As in SystemFR, the values of a type are a set defined from the type:
the values that the definition of typing determines to have it (`Oracle.Det`), in finitely many
steps from the values of the types that it refers to. An expression has a type when it
evaluates, with some fuel, to a value of that type (`Reduces`), so typing includes termination,
and a typing rule is a lemma that preserves this meaning.

- `HasType`, `Evals`, `Reduces`, `Holds` and `Subtype` are the semantic judgments in an
  environment; `Sat Γ env` says that `env` binds the variables of the context `Γ` to values of
  their types, and `SemTyped Γ e T` is the open judgment.
- The meaning of refinement and Pi types, as propositions (`hasType_refinement`, `hasType_pi`),
  and that of the parameters of a Pi or Sigma type (`paramsHaveTypes_cons`).
- A sound oracle answers that a value of a type has it (`HasType.answer`), and it is no
  hypothesis of the meaning of types: no theorem here assumes that a question is well-founded.
- The first rules: variables, `let`, `if`, `assume`, subsumption, refinements, and the
  introduction and elimination of Pi types (`hasType_lambda`, `reduces_lambda`, `reduces_app`).

A value is determined not to have a type as well (`O.Det _ false`), and a type that refers to
itself through a quantifier may leave a value undetermined. A function of a Pi type returns a
value of the result type on all arguments that aren't determined not to have the parameter types
(`ParamsMayHaveTypes`): those of the parameter types, where the parameter types determine all
values (`ParamsMayHaveTypes.of_wf`).

Stainless's function types are total, as SystemFR's: the rules are stated of programs whose
function types are (`Total`, the semantics' `TotalFunctions`), and they prove it. A closure has a
Pi type when it returns on all values of the parameter types (`PiTerminates`) and every call
that returns returns a value of the result type (`PiPartial`). Pi introduction proves both from
the body reducing at the result type on these values (`hasType_lambda`), and Pi elimination
gives SystemFR's statement (`reduces_app`).
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable (O : Oracle) (P : Program)

/-- The value `v` has type `T` in the environment `env`. -/
def HasType (env : Env) (v : Value) (T : Ty) : Prop := O.Det (.has_type P env v T) true

/-- The values `vs` have the types of the parameters `ps`, each bound for the next ones. -/
def ParamsHaveTypes (env : Env) (vs : List Value) (ps : List Param) : Prop :=
  O.Det (.params_have_types P env vs ps) true

/-- The values `vs` aren't determined not to have the types of the parameters `ps`. -/
def ParamsMayHaveTypes (env : Env) (vs : List Value) (ps : List Param) : Prop :=
  ¬ O.Det (.params_have_types P env vs ps) false

/-- The values `vs` have the types `ts`. -/
def HaveTypes (env : Env) (vs : List Value) (ts : List Ty) : Prop :=
  O.Det (.have_types P env vs ts) true

/-- The values `vs` aren't determined not to have the types `ts`. -/
def MayHaveTypes (env : Env) (vs : List Value) (ts : List Ty) : Prop :=
  ¬ O.Det (.have_types P env vs ts) false

/-- The value `v` has the shape of `T`: its type without any refinements or invariants. -/
def HasShape (env : Env) (v : Value) (T : Ty) : Prop := O.Det (.has_shape P env v T) true

/-- The values `vs` aren't determined not to have the shapes of `ts`. -/
def MayHaveShapes (env : Env) (vs : List Value) (ts : List Ty) : Prop :=
  ¬ O.Det (.have_shapes P env vs ts) false

/-- `e` evaluates to `v` with some fuel. -/
def Evals (env : Env) (e : Expr) (v : Value) : Prop := ∃ fuel, eval O P fuel env e = .Ok v

/-- The expressions `es` evaluate to `vs` with some fuel. -/
def EvalsList (env : Env) (es : List Expr) (vs : List Value) : Prop :=
  ∃ fuel, eval_list O P fuel env es = .Ok vs

/-- `e` evaluates to a value of type `T`: SystemFR's `[ρ ⊨ t : T]`. -/
def Reduces (env : Env) (e : Expr) (T : Ty) : Prop :=
  ∃ v, Evals O P env e v ∧ HasType O P env v T

/-- The value `v` is `true`, or a proposition that holds. -/
def ValueHolds : Value → Prop
  | .BoolV b => b = true
  | .PropV t env => O.Det (.prop_holds P env t) true
  | _ => False

/-- The predicate `p` holds: it evaluates to `true`, or to a proposition that holds (Inox's
`holds`). -/
def Holds (env : Env) (p : Expr) : Prop := ∃ v, Evals O P env p v ∧ ValueHolds O P v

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

/-- The program's function types are total (`TotalFunctions`): the typing rules are stated of
such programs, and Pi introduction proves that the functions it types are. -/
def Total : Program → Prop
  | .Program _ _ _ _ _ ft => ft = .TotalFunctions

/-- Whenever the closure `f` returns on values that may have the parameter types, it returns a
value of the result type, both at the erased types and at the dependent ones. -/
def PiPartial (env : Env) (f : Value) (ps : List Param) (to : Ty) : Prop :=
  ∀ vs fuel r bs, bind_all (param_ids ps) vs = .Ok bs → apply O P fuel f vs = .Ok r →
    (MayHaveShapes O P env vs (erase_params ps) → HasShape O P env r (erase to)) ∧
    (MayHaveTypes O P env vs (erase_params ps) → HasType O P env r (erase to)) ∧
    (ParamsMayHaveTypes O P env vs ps →
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to)

/-- The closure `f` returns on all values that may have the parameter types. -/
def PiTerminates (env : Env) (f : Value) (ps : List Param) : Prop :=
  ∀ vs, ParamsMayHaveTypes O P env vs ps → ∃ fuel r, apply O P fuel f vs = .Ok r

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

/-- The answers that agree with determination, `true` on the undetermined typings of lists of
values and `false` on the other undetermined questions. -/
def listTyping : Question → Bool
  | .have_types .. => true
  | .have_shapes .. => true
  | .params_have_types .. => true
  | _ => false

noncomputable def upper (O : Oracle) : Question → Bool := O.fill listTyping

theorem upper_have_types {env : Env} {vs : List Value} {ts : List Ty} :
    upper O (.have_types P env vs ts) = true ↔ MayHaveTypes O P env vs ts :=
  Oracle.fill_true_of rfl

theorem upper_params {env : Env} {vs : List Value} {ps : List Param} :
    upper O (.params_have_types P env vs ps) = true ↔ ParamsMayHaveTypes O P env vs ps :=
  Oracle.fill_true_of rfl

theorem upper_have_shapes {env : Env} {vs : List Value} {ts : List Ty} :
    upper O (.have_shapes P env vs ts) = true ↔ MayHaveShapes O P env vs ts :=
  Oracle.fill_true_of rfl

theorem upper_has_shape {env : Env} {v : Value} {T : Ty} :
    upper O (.has_shape P env v T) = true ↔ HasShape O P env v T :=
  Oracle.fill_true rfl

theorem upper_ne {r : Question} (h : O.fill listTyping r = false) : ¬ upper O r = true := by
  rw [upper, h]; simp

theorem upper_has_type {env : Env} {v : Value} {T : Ty} :
    upper O (.has_type P env v T) = true ↔ HasType O P env v T :=
  Oracle.fill_true rfl

theorem HasType.answer (hO : O.Sound) {env : Env} {v : Value} {T : Ty}
    (h : HasType O P env v T) : O.has_type P env v T = true := hO.det h

/-- Where the typing of `v` at `T` is well-founded, the answer of a sound oracle is its
meaning. -/
theorem hasType_of_answer (hO : O.Sound) {env : Env} {v : Value} {T : Ty}
    (hw : O.WF (.has_type P env v T)) (h : O.has_type P env v T = true) : HasType O P env v T :=
  hO.det_true hw h

theorem ParamsHaveTypes.may {env : Env} {vs : List Value} {ps : List Param}
    (h : ParamsHaveTypes O P env vs ps) : ParamsMayHaveTypes O P env vs ps :=
  fun h' => Bool.noConfusion (Oracle.Det.functional _ _ _ h' h)

theorem HaveTypes.may {env : Env} {vs : List Value} {ts : List Ty}
    (h : HaveTypes O P env vs ts) : MayHaveTypes O P env vs ts :=
  fun h' => Bool.noConfusion (Oracle.Det.functional _ _ _ h' h)

/-- Where the parameter types determine the values, those that may have them have them. -/
theorem ParamsMayHaveTypes.of_wf {env : Env} {vs : List Value} {ps : List Param}
    (hw : O.WF (.params_have_types P env vs ps)) (h : ParamsMayHaveTypes O P env vs ps) :
    ParamsHaveTypes O P env vs ps := by
  obtain ⟨β, hβ⟩ := hw
  cases β
  · exact absurd hβ h
  · exact hβ

theorem MayHaveTypes.of_wf {env : Env} {vs : List Value} {ts : List Ty}
    (hw : O.WF (.have_types P env vs ts)) (h : MayHaveTypes O P env vs ts) :
    HaveTypes O P env vs ts := by
  obtain ⟨β, hβ⟩ := hw
  cases β
  · exact absurd hβ h
  · exact hβ

theorem hasType_refinement {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr} :
    HasType O P env v (.RefinementType x u p) ↔
      HasType O P env v u ∧ O.Det (.holds P (env_bind env x v) p) true := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fill_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem valueHolds_of_with {v : Value} (h : value_holds_with O O.detAnswer P v = true) :
    ValueHolds O P v := by
  cases v <;> simp only [value_holds_with] at h <;> try (first | exact h | cases h; done)
  · next t env =>
    have he : ∃ β, O.Det (.prop_holds P env t) β := by
      apply Classical.byContradiction
      intro hn
      unfold Oracle.detAnswer at h
      rw [dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
    obtain ⟨β, hβ⟩ := he
    rw [Oracle.detAnswer_eq hβ] at h
    subst h; exact hβ

theorem ValueHolds.with {v : Value} (h : ValueHolds O P v) {qa : Question → Bool}
    (hqa : O.Consistent qa) : value_holds_with O qa P v = true := by
  cases v <;> simp only [ValueHolds] at h <;> try cases h
  · rfl
  · exact hqa _ _ h

/-- A predicate is determined to hold when it evaluates to `true`, or to a proposition that is
determined to hold. -/
theorem holds_iff {env : Env} {p : Expr} : O.Det (.holds P env p) true ↔ Holds O P env p := by
  constructor
  · intro h
    have := h.rhs Oracle.consistent_detAnswer
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at this
    obtain ⟨fuel, v, hv, hh⟩ := this
    exact ⟨v, ⟨fuel, hv⟩, valueHolds_of_with hh⟩
  · rintro ⟨v, ⟨fuel, hv⟩, hh⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨fuel, v, hv, hh.with hqa⟩

theorem paramsHaveTypes_nil {env : Env} : ParamsHaveTypes O P env [] [] :=
  Oracle.Det.leaf fun _ _ => rfl

/-- Values have the types of parameters when each has its type, where the earlier parameters
are bound to the earlier values. -/
theorem paramsHaveTypes_cons {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty}
    {ps : List Param} :
    ParamsHaveTypes O P env (v :: rest) (.Param x t :: ps) ↔
      HasType O P env v t ∧ ParamsHaveTypes O P (env_bind env x v) rest ps := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fill_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem haveTypes_nil {env : Env} : HaveTypes O P env [] [] :=
  Oracle.Det.leaf fun _ _ => rfl

theorem haveTypes_cons {env : Env} {v : Value} {rest : List Value} {t : Ty} {ts : List Ty} :
    HaveTypes O P env (v :: rest) (t :: ts) ↔
      HasType O P env v t ∧ HaveTypes O P env rest ts := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fill_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem piPartial_iff {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    O.Det (.pi_has_type P env f ps to) true ↔ PiPartial O P env f ps to := by
  constructor
  · intro h vs fuel r bs hbs hr
    have := h.rhs (Oracle.consistent_fill _ : O.Consistent (upper O))
    simp only [Oracle.rhsWith, decide_eq_true_eq] at this
    have := this vs fuel r bs
    simp only [hbs, hr, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rcases this.1 with h1 | h1
      · exact absurd (upper_have_shapes.mpr hm) (upper_ne h1)
      · exact upper_has_shape.mp h1
    · rcases this.2.1 with h1 | h1
      · exact absurd (upper_have_types.mpr hm) (upper_ne h1)
      · exact upper_has_type.mp h1
    · rcases this.2.2 with h1 | h1
      · exact absurd (upper_params.mpr hm) (upper_ne h1)
      · exact upper_has_type.mp h1
  · intro h
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r bs
    by_cases h1 : bind_all (param_ids ps) vs = .Ok bs <;>
      by_cases h2 : apply O P fuel f vs = .Ok r <;> simp [h1, h2]
    obtain ⟨hs, ha, hb⟩ := h vs fuel r bs h1 h2
    refine ⟨?_, ?_, ?_⟩
    · by_cases hd : O.Det (.have_shapes P env vs (erase_params ps)) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (hs hd))
    · by_cases hd : O.Det (.have_types P env vs (erase_params ps)) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (ha hd))
    · by_cases hd : O.Det (.params_have_types P env vs ps) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (hb hd))

theorem piTerminates_iff {env : Env} {f : Value} {ps : List Param} :
    O.Det (.pi_terminates P env f ps) true ↔ (Total P → PiTerminates O P env f ps) := by
  cases P with
  | Program fs cs ss is eq ft =>
    cases ft
    · simp only [Total]
      constructor
      · intro _ h; cases h
      · intro _; exact Oracle.Det.leaf fun _ _ => rfl
    · simp only [Total, forall_const]
      constructor
      · intro h vs hm
        have := h.rhs (Oracle.consistent_fill _ : O.Consistent (upper O))
        simp only [Oracle.rhsWith, decide_eq_true_eq] at this
        have := this vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        rcases this with h1 | h1
        · exact absurd (upper_params.mpr hm) (upper_ne h1)
        · exact h1
      · intro h
        refine Oracle.Det.step fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.Det
            (.params_have_types (.Program fs cs ss is eq .TotalFunctions) env vs ps) false
        · exact Or.inl (hqa _ _ hd)
        · exact Or.inr (h vs hd)

/-- A Pi type is a partial-correctness statement: whenever the closure returns, its result has
the result type. When the program's function types are total, the closure also returns on all
values of the parameter types. -/
theorem hasType_pi {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    HasType O P env f (.PiType ps to) ↔
      ∃ params body cenv, f = .ClosureV params body cenv ∧
        erase_all (O.resolve_all (env_types cenv) (param_types params)) =
          erase_params (O.resolve_params (env_types env) ps) ∧
        PiPartial O P env f ps to ∧ (Total P → PiTerminates O P env f ps) := by
  rw [← piPartial_iff, ← piTerminates_iff]
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp only [Oracle.rhsWith] at this
    cases f <;> try cases this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Oracle.fill_true] at this
    exact ⟨_, _, _, rfl, this.1.1, this.1.2, this.2⟩
  · rintro ⟨params, body, cenv, rfl, he, h1, h2⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; simp [he]

/-- Parameters whose types the tail of the values is determined not to have. -/
theorem params_cons_false {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty}
    {ps : List Param} (h : O.Det (.params_have_types P (env_bind env x v) rest ps) false) :
    O.Det (.params_have_types P env (v :: rest) (.Param x t :: ps)) false := by
  refine Oracle.Det.step fun qa hqa => ?_
  simp only [Oracle.rhsWith]
  rw [hqa _ _ h]; simp

/-- Values that may have the types of parameters can be bound to their names. -/
theorem bind_all_ok {env : Env} {vs : List Value} {ps : List Param}
    (h : ParamsMayHaveTypes O P env vs ps) : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
  induction vs generalizing env ps with
  | nil =>
    cases ps with
    | nil => exact ⟨[], by simp [param_ids, bind_all]⟩
    | cons _ _ => exact absurd (Oracle.Det.leaf fun _ _ => rfl) h
  | cons v rest ih =>
    cases ps with
    | nil => exact absurd (Oracle.Det.leaf fun _ _ => rfl) h
    | cons p more =>
      obtain ⟨x, t⟩ := p
      obtain ⟨bs, hbs⟩ := ih (env := env_bind env x v) (ps := more)
        fun hd => h (params_cons_false hd)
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
theorem reduces_refine {env : Env} {e : Expr} {x : Id} {u : Ty} {p : Expr}
    (he : Reduces O P env e u) (hp : ∀ v, Evals O P env e v → Holds O P (env_bind env x v) p) :
    Reduces O P env e (.RefinementType x u p) := by
  obtain ⟨v, hv, hu⟩ := he
  exact ⟨v, hv, hasType_refinement.mpr ⟨hu, holds_iff.mpr (hp v hv)⟩⟩

/-- Refinement elimination: a refinement type is a subtype of its base type. -/
theorem subtype_refinement {env : Env} {x : Id} {u : Ty} {p : Expr} :
    Subtype O P env (.RefinementType x u p) u :=
  fun _ h => (hasType_refinement.mp h).1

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
theorem piTerminates_closure (hO : O.Sound) {env cenv : Env} {params ps : List Param}
    {body : Expr} (hids : param_ids params = param_ids ps)
    (hterm : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      ∃ r, Evals O P (.Env (env_types cenv) (append_env bs (env_vars cenv))) body r) :
    PiTerminates O P env (.ClosureV params body cenv) ps := by
  intro vs hvs
  obtain ⟨bs, hbs⟩ := bind_all_ok hvs
  obtain ⟨r, n, hn⟩ := hterm vs bs hvs hbs
  refine ⟨max n 0 + 1, r, ?_⟩
  cases cenv with
  | Env tys vars =>
    simp only [env_types, env_vars] at hn
    rw [apply, dite_eq_right_of_eq_false (eq_false (by omega)), hids, hbs]
    simpa using eval_mono hO (by omega) hn

/-- Pi introduction, SystemFR's rule: a lambda whose body reduces at the result type on all
values of the parameter types. The lambda's parameters and the type's are named alike, so that
the body's environment is the one that interprets the result type. The semantics also types the
result at the erased types, on the values of the erased parameter types where the body
returns. -/
theorem hasType_lambda (hO : O.Sound) {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    {cenv : Env} (hty : env_types cenv = env_types env)
    (hc : ∀ vs bs, bind_all (param_ids ps) vs = .Ok bs → ∀ n,
      eval O P n (.Env (env_types cenv) (append_env bs (env_vars cenv))) body =
        eval O P n (.Env (env_types env) (append_env bs (env_vars env))) body)
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (O.resolve_all (env_types env) (param_types params)) =
      erase_params (O.resolve_params (env_types env) ps))
    (herased : ∀ vs bs r, MayHaveTypes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P env r (erase to))
    (hshape : ∀ vs bs r, MayHaveShapes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasShape O P env r (erase to))
    (hb : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Reduces O P (.Env (env_types env) (append_env bs (env_vars env))) body to) :
    HasType O P env (.ClosureV params body cenv) (.PiType ps to) := by
  refine hasType_pi.mpr ⟨params, body, cenv, rfl, by rw [hty]; exact herase,
    fun vs fuel r bs hbs hr => ?_, fun _ => piTerminates_closure hO hids fun vs bs hvs hbs => ?_⟩
  · have hev : Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r := by
      obtain ⟨n, hn⟩ := evals_of_apply (hids ▸ hbs) hr
      exact ⟨n, by rw [← hc vs bs hbs n]; exact hn⟩
    refine ⟨fun h => hshape vs bs r h hbs hev, fun h => herased vs bs r h hbs hev, fun h => ?_⟩
    obtain ⟨r', hr', ht⟩ := hb vs bs h hbs
    exact Evals.unique hO hr' hev ▸ ht
  · obtain ⟨r, ⟨n, hn⟩, _⟩ := hb vs bs hvs hbs
    exact ⟨r, n, by rw [hc vs bs hbs n]; exact hn⟩

theorem reduces_lambda (hO : O.Sound) {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (O.resolve_all (env_types env) (param_types params)) =
      erase_params (O.resolve_params (env_types env) ps))
    (herased : ∀ vs bs r, MayHaveTypes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P env r (erase to))
    (hshape : ∀ vs bs r, MayHaveShapes O P env vs (erase_params ps) →
      bind_all (param_ids ps) vs = .Ok bs →
      Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasShape O P env r (erase to))
    (hb : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Reduces O P (.Env (env_types env) (append_env bs (env_vars env))) body to) :
    Reduces O P env (.Lambda params body) (.PiType ps to) :=
  ⟨.ClosureV params body (capture env (.Lambda params body)), ⟨0, by rw [eval]⟩,
    hasType_lambda hO (by cases env; simp [capture, env_types])
      (fun _ _ hbs n => Stainless.Local.eval_lambda_body (by rw [hids]; exact hbs) env n)
      hids herase herased hshape hb⟩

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

/-- Pi elimination, SystemFR's rule. Applying a function of a Pi type
to arguments of its parameter types returns a value of the result type, interpreted where the
parameters are bound to the arguments. -/
theorem reduces_app (hO : O.Sound) (hT : Total P) {env : Env} {callee : Expr} {args : List Expr}
    {f : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps) :
    ∃ bs r, bind_all (param_ids ps) vs = .Ok bs ∧ Evals O P env (.Application callee args) r ∧
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to := by
  obtain ⟨_, _, _, _, _, hall, hterm⟩ := hasType_pi.mp hpi
  obtain ⟨bs, hbs⟩ := bind_all_ok hvs.may
  obtain ⟨k, r, hk⟩ := hterm hT vs hvs.may
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hargs
  refine ⟨bs, r, hbs, ⟨max (max n m) k, ?_⟩, (hall vs k r bs hbs hk).2.2 hvs.may⟩
  rw [eval, eval_mono hO (by omega) hn]
  dsimp only
  rw [eval_list_mono hO (by omega) hm]
  exact apply_mono hO (by omega) hk

end

end Stainless.Typing
