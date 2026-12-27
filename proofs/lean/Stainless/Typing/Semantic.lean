/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Mono
import Stainless.DetA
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

A value is determined not to have a type as well (`O.DetA _ false`), and a type that refers to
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
def HasType (env : Env) (v : Value) (T : Ty) : Prop := O.DetA (.has_type P env v T) true

/-- The values `vs` have the types of the parameters `ps`, each bound for the next ones. -/
def ParamsHaveTypes (env : Env) (vs : List Value) (ps : List Param) : Prop :=
  O.DetA (.params_have_types P env vs ps) true

/-- The values `vs` aren't determined not to have the types of the parameters `ps`. -/
def ParamsMayHaveTypes (env : Env) (vs : List Value) (ps : List Param) : Prop :=
  ¬ O.DetA (.params_have_types P env vs ps) false

/-- The values `vs` have the types `ts`. -/
def HaveTypes (env : Env) (vs : List Value) (ts : List Ty) : Prop :=
  O.DetA (.have_types P env vs ts) true

/-- The values `vs` aren't determined not to have the types `ts`. -/
def MayHaveTypes (env : Env) (vs : List Value) (ts : List Ty) : Prop :=
  ¬ O.DetA (.have_types P env vs ts) false

/-- `e` evaluates to `v` with some fuel. -/
def Evals (env : Env) (e : Expr) (v : Value) : Prop := ∃ fuel, eval O.lowA P true fuel env e = .Ok v

/-- `e` evaluates to `v` with some fuel where every assumption is taken to hold: the evaluations
a closure's type speaks of (`PiPartial`). -/
def EvalsH (env : Env) (e : Expr) (v : Value) : Prop := ∃ fuel, eval O.highA P true fuel env e = .Ok v

/-- The expressions `es` evaluate to `vs` with some fuel. -/
def EvalsList (env : Env) (es : List Expr) (vs : List Value) : Prop :=
  ∃ fuel, eval_list O.lowA P true fuel env es = .Ok vs

/-- `e` evaluates to a value of type `T`: SystemFR's `[ρ ⊨ t : T]`. -/
def Reduces (env : Env) (e : Expr) (T : Ty) : Prop :=
  ∃ v, Evals O P env e v ∧ HasType O P env v T

/-- The value `v` is `true`, or a proposition that holds. -/
def ValueHolds : Value → Prop
  | .BoolV b => b = true
  | .PropV t env => O.DetA (.prop_holds P env t) true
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
  ∀ vs fuel r bs, bind_all (param_ids ps) vs = .Ok bs → apply O.highA P true fuel f vs = .Ok r →
    (MayHaveTypes O P (.Env [] (env_vars env)) vs
        (erase_params (O.resolve_params (env_types env) ps)) →
      HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to))) ∧
    (ParamsMayHaveTypes O P env vs ps →
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to)

/-- The closure `f` returns on all values that may have the parameter types. -/
def PiTerminates (env : Env) (f : Value) (ps : List Param) : Prop :=
  ∀ vs, ParamsMayHaveTypes O P env vs ps → ∃ fuel r, apply O.lowA P true fuel f vs = .Ok r

end

section
variable {O : Oracle} {P : Program}

/-! ## Evaluation with some fuel -/

theorem eval_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {e : Expr} {v : Value}
    (h : eval O.lowA P true n env e = .Ok v) : eval O.lowA P true m env e = .Ok v :=
  (eval_mono_all hO.toSoundRest.lowA hnm e env).ok h

theorem eval_list_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {es : List Expr}
    {vs : List Value} (h : eval_list O.lowA P true n env es = .Ok vs) : eval_list O.lowA P true m env es = .Ok vs :=
  (le_eval_list fun a _ => eval_mono_all hO.toSoundRest.lowA hnm a env).ok h

theorem apply_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {f : Value} {vs : List Value}
    {v : Value} (h : apply O.lowA P true n f vs = .Ok v) : apply O.lowA P true m f vs = .Ok v :=
  (apply_mono_all hO.toSoundRest.lowA hnm f vs).ok h

theorem fillA_low_le_high : ∀ q, O.fillA (fun _ => false) q = true → O.fillA (fun _ => true) q = true := by
  intro q h
  unfold Oracle.fillA at h ⊢
  by_cases h1 : O.DetA q true
  · simp [h1]
  · by_cases h2 : O.DetA q false <;> simp [h1, h2] at h ⊢

/-- An evaluation where assumptions hold finds the value that one where they don't finds. -/
theorem EvalsH.eq_of_evals (hO : O.Sound) {env : Env} {e : Expr} {v w : Value}
    (hv : EvalsH O P env e v) (hw : Evals O P env e w) : v = w := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  have hm' : eval O.highA P true m env e = .Ok w := by
    rw [eval_lowA] at hm; rw [eval_highA]
    exact eval_with_ok_mono fillA_low_le_high hm
  have h1 := (eval_mono_all hO.toSoundRest.highA (Int.le_max_left n m) e env).ok hn
  have h2 := (eval_mono_all hO.toSoundRest.highA (Int.le_max_right n m) e env).ok hm'
  rw [h1] at h2; cases h2; rfl

/-- An evaluation where assumptions don't hold is one where they do. -/
theorem Evals.highA {env : Env} {e : Expr} {v : Value} (h : Evals O P env e v) : EvalsH O P env e v := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [eval_lowA] at hn; rw [eval_highA]
  exact eval_with_ok_mono fillA_low_le_high hn

/-- An expression evaluates to at most one value, whatever fuel finds it. -/
theorem Evals.toH {env : Env} {e : Expr} {v : Value} (h : Evals O P env e v) :
    EvalsH O P env e v :=
  h.highA

theorem EvalsH.unique (hO : O.Sound) {env : Env} {e : Expr} {v w : Value}
    (hv : EvalsH O P env e v) (hw : EvalsH O P env e w) : v = w := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  have h1 := (eval_mono_all hO.toSoundRest.highA (Int.le_max_left n m) e env).ok hn
  have h2 := (eval_mono_all hO.toSoundRest.highA (Int.le_max_right n m) e env).ok hm
  rw [h1] at h2; cases h2; rfl

theorem Evals.unique (hO : O.Sound) {env : Env} {e : Expr} {v w : Value}
    (hv : Evals O P env e v) (hw : Evals O P env e w) : v = w := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨m, hm⟩ := hw
  have h1 := eval_mono hO (Int.le_max_left n m) hn
  have h2 := eval_mono hO (Int.le_max_right n m) hm
  rw [h1] at h2; cases h2; rfl

theorem eval_bool_ok {fuel : Int} {env : Env} {e : Expr} {b : Bool} :
    eval_bool O.lowA P true fuel env e = .Ok b ↔ eval O.lowA P true fuel env e = .Ok (.BoolV b) := by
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
  | .params_have_types .. => true
  | _ => false

noncomputable def upper (O : Oracle) : Question → Bool := O.fillA listTyping

theorem respecting_sq_of_qe {f : Question → Bool}
    (h : ∀ r r', Equivalent.QE r r' → f r = f r') : Respecting Equivalent.SQ f := by
  rintro r r' (rfl | hg)
  · rfl
  · induction hg with
    | step hq => exact h _ _ hq
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem respecting_listTyping : Respecting Equivalent.SQ listTyping :=
  respecting_sq_of_qe fun r r' h => by
    cases r <;> cases r' <;> simp only [Equivalent.QE] at h <;> first | rfl | exact h.elim

theorem respecting_upper (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    Respecting Equivalent.SQ (upper O) :=
  Oracle.respecting_fillA hO hV respecting_listTyping

theorem upper_have_types (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ts : List Ty} :
    upper O (.have_types P env vs ts) = true ↔ MayHaveTypes O P env vs ts :=
  Oracle.fillA_true_of hO hV rfl

theorem upper_params (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ps : List Param} :
    upper O (.params_have_types P env vs ps) = true ↔ ParamsMayHaveTypes O P env vs ps :=
  Oracle.fillA_true_of hO hV rfl

theorem upper_ne {r : Question} (h : O.fillA listTyping r = false) : ¬ upper O r = true := by
  rw [upper, h]; simp

theorem upper_has_type {env : Env} {v : Value} {T : Ty} :
    upper O (.has_type P env v T) = true ↔ HasType O P env v T :=
  Oracle.fillA_true rfl

/-- `listTyping`, where an assumption that isn't determined is answered as holding: the answers
of the most values that a closure returns. -/
def listTypingH : Question → Bool
  | .have_types .. => true
  | .params_have_types .. => true
  | .assumption_holds .. => true
  | .assumption_fails .. => true
  | _ => false

noncomputable def upperH (O : Oracle) : Question → Bool := O.fillA listTypingH

theorem respecting_listTypingH : Respecting Equivalent.SQ listTypingH :=
  respecting_sq_of_qe fun r r' h => by
    cases r <;> cases r' <;> simp only [Equivalent.QE] at h <;> first | rfl | exact h.elim

theorem respecting_upperH (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    Respecting Equivalent.SQ (upperH O) :=
  Oracle.respecting_fillA hO hV respecting_listTypingH

theorem upperH_have_types (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ts : List Ty} :
    upperH O (.have_types P env vs ts) = true ↔ MayHaveTypes O P env vs ts :=
  Oracle.fillA_true_of hO hV rfl

theorem upperH_params (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ps : List Param} :
    upperH O (.params_have_types P env vs ps) = true ↔ ParamsMayHaveTypes O P env vs ps :=
  Oracle.fillA_true_of hO hV rfl

theorem upperH_ne {r : Question} (h : O.fillA listTypingH r = false) : ¬ upperH O r = true := by
  rw [upperH, h]; simp

theorem upperH_has_type {env : Env} {v : Value} {T : Ty} :
    upperH O (.has_type P env v T) = true ↔ HasType O P env v T :=
  Oracle.fillA_true rfl

/-- `upper` answers the assumptions as the least answers do, and `upperH` as the most. -/
theorem agree_upper_low : AgreeGuard (upper O) (O.fillA fun _ => false) :=
  ⟨fun _ _ _ => Oracle.fillA_congr rfl, fun _ _ _ => Oracle.fillA_congr rfl⟩

theorem agree_upperH_high : AgreeGuard (upperH O) (O.fillA fun _ => true) :=
  ⟨fun _ _ _ => Oracle.fillA_congr rfl, fun _ _ _ => Oracle.fillA_congr rfl⟩

theorem HasType.answer {env : Env} {v : Value} {T : Ty}
    (hO : ∀ q β, O.DetA q β → O.answer q = β) (h : HasType O P env v T) :
    O.has_type P env v T = true := hO _ _ h

/-- Where the typing of `v` at `T` is well-founded, the answer of a sound oracle is its
meaning. -/
theorem hasType_of_answer (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {v : Value} {T : Ty}
    (hw : O.WF (.has_type P env v T)) (h : O.has_type P env v T = true) : HasType O P env v T :=
  (hO.det_true hw h).detA hO hV

theorem ParamsHaveTypes.may (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ps : List Param}
    (h : ParamsHaveTypes O P env vs ps) : ParamsMayHaveTypes O P env vs ps :=
  fun h' => Bool.noConfusion (Oracle.DetA.functional hO hV _ _ _ h' h)

theorem HaveTypes.may (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ts : List Ty}
    (h : HaveTypes O P env vs ts) : MayHaveTypes O P env vs ts :=
  fun h' => Bool.noConfusion (Oracle.DetA.functional hO hV _ _ _ h' h)

/-- Where the parameter types determine the values, those that may have them have them. -/
theorem ParamsMayHaveTypes.of_wf (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ps : List Param}
    (hw : O.WF (.params_have_types P env vs ps)) (h : ParamsMayHaveTypes O P env vs ps) :
    ParamsHaveTypes O P env vs ps := by
  obtain ⟨β, hβ⟩ := hw
  cases β
  · exact absurd (hβ.detA hO hV) h
  · exact hβ.detA hO hV

theorem MayHaveTypes.of_wf (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ts : List Ty}
    (hw : O.WF (.have_types P env vs ts)) (h : MayHaveTypes O P env vs ts) :
    HaveTypes O P env vs ts := by
  obtain ⟨β, hβ⟩ := hw
  cases β
  · exact absurd (hβ.detA hO hV) h
  · exact hβ.detA hO hV

theorem hasType_refinement (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {v : Value} {x : Id} {u : Ty} {p : Expr} :
    HasType O P env v (.RefinementType x u p) ↔
      HasType O P env v u ∧ O.DetA (.holds P (env_bind env x v) p) true := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem valueHolds_of_with (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {v : Value} (h : value_holds_with O O.detAnswerA P v = true) :
    ValueHolds O P v := by
  cases v <;> simp only [value_holds_with] at h <;> try (first | exact h | cases h; done)
  · next t env =>
    have he : ∃ β, O.DetA (.prop_holds P env t) β := by
      apply Classical.byContradiction
      intro hn
      unfold Oracle.detAnswerA at h
      rw [dite_eq_right_of_eq_false (eq_false hn)] at h; cases h
    obtain ⟨β, hβ⟩ := he
    rw [Oracle.detAnswerA_eq hO hV hβ] at h
    subst h; exact hβ

theorem ValueHolds.with {v : Value} (h : ValueHolds O P v) {qa : Question → Bool}
    (hqa : O.ConsistentA qa) : value_holds_with O qa P v = true := by
  cases v <;> simp only [ValueHolds] at h <;> try cases h
  · rfl
  · exact hqa _ _ h

/-- A predicate is determined to hold when it evaluates to `true`, or to a proposition that is
determined to hold. -/
theorem valueHolds_of_fill {v : Value} (h : value_holds_with O (O.fillA fun _ => false) P v = true) :
    ValueHolds O P v := by
  cases v <;> simp only [value_holds_with] at h <;> try (first | exact h | cases h; done)
  · exact (Oracle.fillA_true rfl).mp h

/-- A predicate is determined to hold when it evaluates to `true`, or to a proposition that is
determined to hold. It evaluates with the least answers, and so with all answers that agree with
determination. -/
theorem holds_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {p : Expr} :
    O.DetA (.holds P env p) true ↔ Holds O P env p := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at this
    obtain ⟨fuel, v, hv, hh⟩ := this
    exact ⟨v, ⟨fuel, by rw [eval_lowA]; exact hv⟩, valueHolds_of_fill hh⟩
  · rintro ⟨v, ⟨fuel, hv⟩, hh⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    rw [eval_lowA] at hv
    exact ⟨fuel, v, eval_with_ok_mono (Oracle.ConsistentA.above_fill hqa) hv, hh.with hqa⟩

theorem paramsHaveTypes_nil {env : Env} : ParamsHaveTypes O P env [] [] :=
  Oracle.DetA.leaf fun _ _ => rfl

/-- Values have the types of parameters when each has its type, where the earlier parameters
are bound to the earlier values. -/
theorem paramsHaveTypes_cons (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty} {ps : List Param} :
    ParamsHaveTypes O P env (v :: rest) (.Param x t :: ps) ↔
      HasType O P env v t ∧ ParamsHaveTypes O P (env_bind env x v) rest ps := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem haveTypes_nil {env : Env} : HaveTypes O P env [] [] :=
  Oracle.DetA.leaf fun _ _ => rfl

theorem haveTypes_cons (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {v : Value} {rest : List Value} {t : Ty} {ts : List Ty} :
    HaveTypes O P env (v :: rest) (t :: ts) ↔
      HasType O P env v t ∧ HaveTypes O P env rest ts := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

theorem piPartial_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    O.DetA (.pi_has_type P env f ps to) true ↔ PiPartial O P env f ps to := by
  constructor
  · intro h vs fuel r bs hbs hr
    have := h.rhs (Oracle.consistent_fillA hO hV _ : O.ConsistentA (upperH O))
      (respecting_upperH hO hV)
    simp only [Oracle.rhsWith, decide_eq_true_eq] at this
    have := this vs fuel r bs
    rw [apply_highA] at hr
    have hr' : apply_with O (O.fillA listTypingH) P true fuel f vs = .Ok r := by
      rw [show O.fillA listTypingH = upperH O from rfl,
        apply_with_congr' (fun _ => (agree_upperH_high : AgreeGuard (upperH O) _))]; exact hr
    simp only [hbs, hr', decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases this.1 with h1 | h1
      · exact absurd ((upperH_have_types hO hV).mpr hm) (upperH_ne h1)
      · exact upperH_has_type.mp h1
    · rcases this.2 with h1 | h1
      · exact absurd ((upperH_params hO hV).mpr hm) (upperH_ne h1)
      · exact upperH_has_type.mp h1
  · intro h
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r bs
    by_cases h1 : bind_all (param_ids ps) vs = .Ok bs <;>
      by_cases h2 : apply_with O qa P true fuel f vs = .Ok r <;> simp [h1, h2]
    have h2' : apply O.highA P true fuel f vs = .Ok r := by
      rw [apply_highA]; exact apply_with_ok_mono (Oracle.ConsistentA.below_high hO hV hqa) h2
    obtain ⟨ha, hb⟩ := h vs fuel r bs h1 h2'
    refine ⟨?_, ?_⟩
    · by_cases hd : O.DetA (.have_types P (.Env [] (env_vars env)) vs
        (erase_params (O.resolve_params (env_types env) ps))) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (ha hd))
    · by_cases hd : O.DetA (.params_have_types P env vs ps) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (hb hd))

theorem piTerminates_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {f : Value} {ps : List Param} :
    O.DetA (.pi_terminates P env f ps) true ↔ (Total P → PiTerminates O P env f ps) := by
  cases P with
  | Program fs cs ss is eq ft =>
    cases ft
    · simp only [Total]
      constructor
      · intro _ h; cases h
      · intro _; exact Oracle.DetA.leaf fun _ _ => rfl
    · simp only [Total, forall_const]
      constructor
      · intro h vs hm
        have := h.rhs (Oracle.consistent_fillA hO hV _ : O.ConsistentA (upper O))
          (respecting_upper hO hV)
        simp only [Oracle.rhsWith, decide_eq_true_eq] at this
        have := this vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        rcases this with h1 | h1
        · exact absurd ((upper_params hO hV).mpr hm) (upper_ne h1)
        · obtain ⟨fuel, r, hr⟩ := h1
          refine ⟨fuel, r, ?_⟩
          rw [apply_lowA, ← apply_with_congr' (fun _ => (agree_upper_low : AgreeGuard (upper O) _))]
          exact hr
      · intro h
        refine Oracle.DetA.step hO hV fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.DetA
            (.params_have_types (.Program fs cs ss is eq .TotalFunctions) env vs ps) false
        · exact Or.inl (hqa _ _ hd)
        · obtain ⟨fuel, r, hr⟩ := h vs hd
          rw [apply_lowA] at hr
          exact Or.inr ⟨fuel, r, apply_with_ok_mono (Oracle.ConsistentA.above_fill hqa) hr⟩

/-- A Pi type is a partial-correctness statement: whenever the closure returns, its result has
the result type. When the program's function types are total, the closure also returns on all
values of the parameter types. -/
theorem hasType_pi (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {f : Value} {ps : List Param} {to : Ty} :
    HasType O P env f (.PiType ps to) ↔
      ∃ params body cenv, f = .ClosureV params body cenv ∧
        admitted O P (O.resolve (env_types env) (.PiType ps to)) f = true ∧
        O.DetA (.congruent P f) true ∧
        erase_all (O.resolve_all (env_types cenv) (param_types params)) =
          erase_params (O.resolve_params (env_types env) ps) ∧
        PiPartial O P env f ps to ∧ (Total P → PiTerminates O P env f ps) := by
  rw [← piPartial_iff hO hV, ← piTerminates_iff hO hV]
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases f <;> try cases this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Oracle.fillA_true] at this
    exact ⟨_, _, _, rfl, this.2.2, this.2.1.2, this.1.1, this.1.2, this.2.1.1⟩
  · rintro ⟨params, body, cenv, rfl, ha, hc, he, h1, h2⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2, hqa _ _ hc]; simp [he, ha]

/-- Parameters whose types the tail of the values is determined not to have. -/
theorem params_cons_false (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {v : Value} {rest : List Value} {x : Id} {t : Ty}
    {ps : List Param} (h : O.DetA (.params_have_types P (env_bind env x v) rest ps) false) :
    O.DetA (.params_have_types P env (v :: rest) (.Param x t :: ps)) false := by
  refine Oracle.DetA.step hO hV fun qa hqa => ?_
  simp only [Oracle.rhsWith]
  rw [hqa _ _ h]; simp

/-- Values that may have the types of parameters can be bound to their names. -/
theorem bind_all_ok (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {vs : List Value} {ps : List Param}
    (h : ParamsMayHaveTypes O P env vs ps) : ∃ bs, bind_all (param_ids ps) vs = .Ok bs := by
  induction vs generalizing env ps with
  | nil =>
    cases ps with
    | nil => exact ⟨[], by simp [param_ids, bind_all]⟩
    | cons _ _ => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
  | cons v rest ih =>
    cases ps with
    | nil => exact absurd (Oracle.DetA.leaf fun _ _ => rfl) h
    | cons p more =>
      obtain ⟨x, t⟩ := p
      obtain ⟨bs, hbs⟩ := ih (env := env_bind env x v) (ps := more)
        fun hd => h (params_cons_false hO hV hd)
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
theorem reduces_refine (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {e : Expr} {x : Id} {u : Ty} {p : Expr}
    (he : Reduces O P env e u) (hp : ∀ v, Evals O P env e v → Holds O P (env_bind env x v) p) :
    Reduces O P env e (.RefinementType x u p) := by
  obtain ⟨v, hv, hu⟩ := he
  exact ⟨v, hv, (hasType_refinement hO hV).mpr ⟨hu, (holds_iff hO hV).mpr (hp v hv)⟩⟩

/-- Refinement elimination: a refinement type is a subtype of its base type. -/
theorem subtype_refinement (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {x : Id} {u : Ty} {p : Expr} :
    Subtype O P env (.RefinementType x u p) u :=
  fun _ h => ((hasType_refinement hO hV).mp h).1

/-- Binding identifiers binds each of them. -/
theorem bind_all_binds : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → ∀ z, mem_id z ids = true → Stainless.Local.Binds bs z
  | [], _, _, _, z, hz => by simp [mem_id] at hz
  | _ :: _, [], _, h, _, _ => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h, z, hz => by
    simp only [bind_all] at h
    split at h <;> try (cases h; done)
    next cs hcs =>
    simp only [Result.Ok.injEq] at h
    subst h
    simp only [mem_id, Bool.or_eq_true, decide_eq_true_eq] at hz
    rcases hz with rfl | hz
    · exact ⟨v, List.mem_cons_self⟩
    · obtain ⟨w, hw⟩ := bind_all_binds hcs z hz
      exact ⟨w, List.mem_cons_of_mem _ hw⟩

/-- A lambda's body evaluates in what the lambda captures, after the bindings of the parameters,
as in the whole environment after them. -/
theorem eval_lambda_bind {O' : Oracle} {env : Env} {params : List Param} {body : Expr}
    {vs : List Value} {bs : List Binding} (hbs : bind_all (param_ids params) vs = .Ok bs) (n : Int) :
    eval O' P true n (.Env (env_types (capture env (.Lambda params body)))
        (append_env bs (env_vars (capture env (.Lambda params body))))) body =
      eval O' P true n (.Env (env_types env) (append_env bs (env_vars env))) body :=
  Stainless.Local.eval_lambda_body O' P env params body (bind_all_binds hbs) n

theorem env_types_capture (env : Env) (e : Expr) : env_types (capture env e) = env_types env := by
  cases env; simp [capture, env_types]

/-- A closure that returns has run its body in its environment extended with the arguments. -/
theorem evals_of_apply {params : List Param} {body : Expr} {env : Env} {vs : List Value}
    {bs : List Binding} {fuel : Int} {r : Value} (hbs : bind_all (param_ids params) vs = .Ok bs)
    (h : apply O.highA P true fuel (.ClosureV params body (capture env (.Lambda params body))) vs = .Ok r) :
    EvalsH O P (.Env (env_types env) (append_env bs (env_vars env))) body r := by
  refine ⟨fuel - 1, ?_⟩
  rw [← eval_lambda_bind hbs]
  generalize capture env (.Lambda params body) = cenv at h
  cases cenv with
  | Env tys vars =>
    simp only [apply, hbs] at h
    split at h
    · cases h
    · exact h

/-- A closure whose body returns on all values of the parameter types terminates. -/
theorem piTerminates_closure (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {params ps : List Param} {body : Expr}
    (hids : param_ids params = param_ids ps)
    (hterm : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      ∃ r, Evals O P (.Env (env_types env) (append_env bs (env_vars env))) body r) :
    PiTerminates O P env (.ClosureV params body (capture env (.Lambda params body))) ps := by
  intro vs hvs
  obtain ⟨bs, hbs⟩ := bind_all_ok hO hV hvs
  obtain ⟨r, n, hn⟩ := hterm vs bs hvs hbs
  refine ⟨max n 0 + 1, r, ?_⟩
  have hn' := eval_mono hO (show n ≤ max n 0 + 1 - 1 by omega) hn
  rw [← eval_lambda_bind (hids ▸ hbs)] at hn'
  generalize capture env (.Lambda params body) = cenv at hn'
  cases cenv with
  | Env tys vars =>
    simp only [env_types, env_vars] at hn'
    rw [apply, dite_eq_right_of_eq_false (eq_false (by omega)), hids, hbs]
    simpa using hn'

/-- Pi introduction, SystemFR's rule: a lambda whose body reduces at the result type on all
values of the parameter types. The lambda's parameters and the type's are named alike, so that
the body's environment is the one that interprets the result type. The semantics also types the
result at the erased types, on the values of the erased parameter types where the body
returns. -/
theorem hasType_lambda (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (O.resolve_all (env_types env) (param_types params)) =
      erase_params (O.resolve_params (env_types env) ps))
    (herased : ∀ vs bs r,
      MayHaveTypes O P (.Env [] (env_vars env)) vs
        (erase_params (O.resolve_params (env_types env) ps)) →
      bind_all (param_ids ps) vs = .Ok bs →
      EvalsH O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to)))
    (hb : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Reduces O P (.Env (env_types env) (append_env bs (env_vars env))) body to)
    (hadm : admitted O P (O.resolve (env_types env) (.PiType ps to))
      (.ClosureV params body (capture env (.Lambda params body))) = true)
    (hcong : O.DetA (.congruent P (.ClosureV params body (capture env (.Lambda params body)))) true) :
    HasType O P env (.ClosureV params body (capture env (.Lambda params body))) (.PiType ps to) := by
  refine (hasType_pi hO hV).mpr ⟨params, body, _, rfl, hadm, hcong,
    by rw [env_types_capture]; exact herase,
    fun vs fuel r bs hbs hr => ?_,
    fun _ => piTerminates_closure hO hV hids fun vs bs hvs hbs =>
      (hb vs bs hvs hbs).imp fun _ h => h.1⟩
  have hev := evals_of_apply (hids ▸ hbs) hr
  refine ⟨fun h => herased vs bs r h hbs hev, fun h => ?_⟩
  obtain ⟨r', hr', ht⟩ := hb vs bs h hbs
  exact (EvalsH.eq_of_evals hO hev hr').symm ▸ ht

/-- The closures that a lambda makes are admitted at the lambda's type `T` and congruent:
function types range over admitted congruent closures, so the rules for lambdas ask both. -/
def LamAdmissible (O : Oracle) (P : Program) (params : List Param) (body : Expr) (T : Ty) : Prop :=
  ∀ env, admitted O P (O.resolve (env_types env) T)
    (.ClosureV params body (capture env (.Lambda params body))) = true ∧
    O.DetA (.congruent P (.ClosureV params body (capture env (.Lambda params body)))) true

theorem reduces_lambda (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {env : Env} {params ps : List Param} {body : Expr} {to : Ty}
    (hids : param_ids params = param_ids ps)
    (herase : erase_all (O.resolve_all (env_types env) (param_types params)) =
      erase_params (O.resolve_params (env_types env) ps))
    (herased : ∀ vs bs r,
      MayHaveTypes O P (.Env [] (env_vars env)) vs
        (erase_params (O.resolve_params (env_types env) ps)) →
      bind_all (param_ids ps) vs = .Ok bs →
      EvalsH O P (.Env (env_types env) (append_env bs (env_vars env))) body r →
      HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to)))
    (hb : ∀ vs bs, ParamsMayHaveTypes O P env vs ps → bind_all (param_ids ps) vs = .Ok bs →
      Reduces O P (.Env (env_types env) (append_env bs (env_vars env))) body to)
    (hadm : admitted O P (O.resolve (env_types env) (.PiType ps to))
      (.ClosureV params body (capture env (.Lambda params body))) = true)
    (hcong : O.DetA (.congruent P (.ClosureV params body (capture env (.Lambda params body)))) true) :
    Reduces O P env (.Lambda params body) (.PiType ps to) :=
  ⟨_, ⟨0, by rw [eval]⟩, hasType_lambda hO hV hids herase herased hb hadm hcong⟩

/-- An application that returns has applied the callee's value to the arguments' values. -/
theorem evals_app_inv (hO : O.Sound) {env : Env} {callee : Expr} {args : List Expr} {f r : Value}
    {vs : List Value} (hf : Evals O P env callee f) (hargs : EvalsList O P env args vs)
    (h : Evals O P env (.Application callee args) r) : ∃ fuel, apply O.lowA P true fuel f vs = .Ok r := by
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
theorem reduces_app (hO : O.Sound) (hV : Equivalent.RespectsValues O) (hT : Total P)
    {env : Env} {callee : Expr} {args : List Expr}
    {f : Value} {vs : List Value} {ps : List Param} {to : Ty}
    (hf : Evals O P env callee f) (hpi : HasType O P env f (.PiType ps to))
    (hargs : EvalsList O P env args vs) (hvs : ParamsHaveTypes O P env vs ps) :
    ∃ bs r, bind_all (param_ids ps) vs = .Ok bs ∧ Evals O P env (.Application callee args) r ∧
      HasType O P (.Env (env_types env) (append_env bs (env_vars env))) r to := by
  obtain ⟨_, _, _, _, _, _, _, hall, hterm⟩ := (hasType_pi hO hV).mp hpi
  obtain ⟨bs, hbs⟩ := bind_all_ok hO hV (hvs.may hO hV)
  obtain ⟨k, r, hk⟩ := hterm hT vs (hvs.may hO hV)
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hargs
  have hk' : apply O.highA P true k f vs = .Ok r := by
    rw [apply_lowA] at hk; rw [apply_highA]
    exact apply_with_ok_mono fillA_low_le_high hk
  refine ⟨bs, r, hbs, ⟨max (max n m) k, ?_⟩, (hall vs k r bs hbs hk').2 (hvs.may hO hV)⟩
  rw [eval, eval_mono hO (by omega) hn]
  dsimp only
  rw [eval_list_mono hO (by omega) hm]
  exact apply_mono hO (by omega) hk

end

end Stainless.Typing
