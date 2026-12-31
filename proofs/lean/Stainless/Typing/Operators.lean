/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrows

/-!
# Operators, contracts and refinements

The open rules for the arithmetic on integers (`+`, `-`, `*`, `<`) and the negation of Booleans,
for the contracts (`assert`, `require` and `assume`, whose body is typed where the predicate
holds, and `ensuring`, whose value has the refinement of the postcondition), and SystemFR's
rules for refinement types: the introduction of a refinement whose predicate holds of the value
(a verification condition, which the path conditions prove), and its elimination.
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable {O : Oracle} {P : Program}

theorem evals_plus (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.Plus a b) (.IntV (i + j)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_minus (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.Minus a b) (.IntV (i - j)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_times (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.Times a b) (.IntV (i * j)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_lt (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.LessThan a b) (.BoolV (decide (i < j))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_not (hO : O.Sound) {env : Env} {a : Expr} {b : Bool}
    (ha : Evals O P env a (.BoolV b)) : Evals O P env (.Not a) (.BoolV (!b)) := by
  obtain ⟨n, hn⟩ := ha
  exact ⟨n, by rw [eval, eval_bool_ok.mpr hn]⟩

theorem evals_assert (hO : O.Sound) {env : Env} {p body : Expr} {r : Value}
    (hp : Evals O P env p (.BoolV true)) (hr : Evals O P env body r) :
    Evals O P env (.Assert p body) r := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hr
  refine ⟨max n m, ?_⟩
  rw [eval, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  simpa using eval_mono hO (Int.le_max_right n m) hm

theorem evals_require (hO : O.Sound) {env : Env} {p body : Expr} {r : Value}
    (hp : Evals O P env p (.BoolV true)) (hr : Evals O P env body r) :
    Evals O P env (.Require p body) r := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hr
  refine ⟨max n m, ?_⟩
  rw [eval, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  simpa using eval_mono hO (Int.le_max_right n m) hm

theorem evals_ensuring (hO : O.Sound) {env : Env} {body post : Expr} {res : Id} {v : Value}
    (hb : Evals O P env body v) (hp : Evals O P (env_bind env res v) post (.BoolV true)) :
    Evals O P env (.Ensuring body res post) v := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨m, hm⟩ := hp
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn]
  dsimp only
  rw [eval_bool_ok.mpr (eval_mono hO (Int.le_max_right n m) hm)]
  rfl

theorem evals_gt (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.GreaterThan a b) (.BoolV (decide (j < i))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_le (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.LessEquals a b) (.BoolV (!decide (j < i))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_ge (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.GreaterEquals a b) (.BoolV (!decide (i < j))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  rfl

theorem evals_equals_int (hO : O.Sound) {env : Env} {a b : Expr} {i j : Int}
    (ha : Evals O P env a (.IntV i)) (hb : Evals O P env b (.IntV j)) :
    Evals O P env (.Equals a b) (.BoolV (decide (i = j))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  dsimp only
  rw [Oracle.lowA_value_eq, hO.value_eq]
  simp

theorem evals_equals_bool (hO : O.Sound) {env : Env} {a b : Expr} {x y : Bool}
    (ha : Evals O P env a (.BoolV x)) (hb : Evals O P env b (.BoolV y)) :
    Evals O P env (.Equals a b) (.BoolV (decide (x = y))) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_mono hO (Int.le_max_left n m) hn, eval_mono hO (Int.le_max_right n m) hm]
  dsimp only
  rw [Oracle.lowA_value_eq, hO.value_eq]
  simp

theorem evals_and (hO : O.Sound) {env : Env} {a b : Expr} {x y : Bool}
    (ha : Evals O P env a (.BoolV x)) (hb : Evals O P env b (.BoolV y)) :
    Evals O P env (.And [a, b]) (.BoolV (x && y)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_and, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  cases x
  · rfl
  · simp only [dite_true]
    rw [eval_and, eval_bool_ok.mpr (eval_mono hO (Int.le_max_right n m) hm)]
    cases y
    · rfl
    · simp only [dite_true]; rw [eval_and]; rfl

theorem evals_or (hO : O.Sound) {env : Env} {a b : Expr} {x y : Bool}
    (ha : Evals O P env a (.BoolV x)) (hb : Evals O P env b (.BoolV y)) :
    Evals O P env (.Or [a, b]) (.BoolV (x || y)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_or, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  cases x
  · simp only [Bool.false_eq_true, dite_false]
    rw [eval_or, eval_bool_ok.mpr (eval_mono hO (Int.le_max_right n m) hm)]
    cases y
    · simp only [Bool.false_eq_true, dite_false]; rw [eval_or]; rfl
    · rfl
  · rfl

theorem evals_implies (hO : O.Sound) {env : Env} {a b : Expr} {x y : Bool}
    (ha : Evals O P env a (.BoolV x)) (hb : Evals O P env b (.BoolV y)) :
    Evals O P env (.Implies a b) (.BoolV (!x || y)) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨max n m, ?_⟩
  rw [eval, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
  cases x
  · rfl
  · simp only [dite_true]
    rw [eval_bool_ok.mpr (eval_mono hO (Int.le_max_right n m) hm)]
    cases y <;> rfl

/-- A Boolean operation under a context. -/
theorem semTyped_boolOp {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (op : Expr) (f : Bool → Bool → Bool)
    (hop : ∀ env x y, Evals O P env a (.BoolV x) → Evals O P env b (.BoolV y) →
      Evals O P env op (.BoolV (f x y)))
    (ha : SemTypedIn O P Φ Γ a .BooleanType) (hb : SemTypedIn O P Φ Γ b .BooleanType) :
    SemTypedIn O P Φ Γ op .BooleanType := by
  intro env hs hφ
  obtain ⟨va, hva, hta⟩ := ha env hs hφ
  obtain ⟨vb, hvb, htb⟩ := hb env hs hφ
  obtain ⟨x, rfl⟩ := hasType_bool.mp hta
  obtain ⟨y, rfl⟩ := hasType_bool.mp htb
  exact ⟨_, hop env x y hva hvb, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- The expressions `pre` evaluate to `b`. -/
def AllEval (O : Oracle) (P : Program) (pre : List Expr) (b : Bool) (env : Env) : Prop :=
  ∀ e ∈ pre, Evals O P env e (.BoolV b)

theorem AllEval.snoc {pre : List Expr} {e : Expr} {b : Bool} {env : Env}
    (h : AllEval O P pre b env) (he : Evals O P env e (.BoolV b)) :
    AllEval O P (pre ++ [e]) b env := by
  intro e' hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h e' hm
  · rw [List.mem_singleton.mp hm]; exact he

/-- A conjunction under a context, of which each conjunct is a Boolean where the earlier ones
are true, as the type checker types it. -/
theorem semTyped_andN (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {es : List Expr}
    (h : ∀ pre e post, es = pre ++ e :: post →
      SemTypedIn O P (fun env => Φ env ∧ AllEval O P pre true env) Γ e .BooleanType) :
    SemTypedIn O P Φ Γ (.And es) .BooleanType := by
  intro env hs hφ
  suffices ∀ rest pre, es = pre ++ rest → AllEval O P pre true env →
      ∃ b, Evals O P env (.And rest) (.BoolV b) by
    obtain ⟨b, hb⟩ := this es [] rfl (by intro e h; cases h)
    exact ⟨_, hb, hasType_bool.mpr ⟨_, rfl⟩⟩
  intro rest
  induction rest with
  | nil => exact fun _ _ _ => ⟨true, 0, by rw [eval, eval_and]⟩
  | cons e rest ih =>
    intro pre heq hpre
    obtain ⟨v, ⟨n, hn⟩, ht⟩ := h pre e rest heq env hs ⟨hφ, hpre⟩
    obtain ⟨x, rfl⟩ := hasType_bool.mp ht
    cases x
    · exact ⟨false, n, by rw [eval, eval_and, eval_bool_ok.mpr hn]; rfl⟩
    · obtain ⟨b, m, hm⟩ := ih (pre ++ [e]) (by simp [heq]) (hpre.snoc ⟨n, hn⟩)
      refine ⟨b, max n m, ?_⟩
      have hm' := eval_mono hO (Int.le_max_right n m) hm
      rw [eval] at hm'
      rw [eval, eval_and, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
      simp only [dite_true]
      exact hm'

/-- A disjunction under a context, of which each disjunct is a Boolean where the earlier ones
are false, as the type checker types it. -/
theorem semTyped_orN (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {es : List Expr}
    (h : ∀ pre e post, es = pre ++ e :: post →
      SemTypedIn O P (fun env => Φ env ∧ AllEval O P pre false env) Γ e .BooleanType) :
    SemTypedIn O P Φ Γ (.Or es) .BooleanType := by
  intro env hs hφ
  suffices ∀ rest pre, es = pre ++ rest → AllEval O P pre false env →
      ∃ b, Evals O P env (.Or rest) (.BoolV b) by
    obtain ⟨b, hb⟩ := this es [] rfl (by intro e h; cases h)
    exact ⟨_, hb, hasType_bool.mpr ⟨_, rfl⟩⟩
  intro rest
  induction rest with
  | nil => exact fun _ _ _ => ⟨false, 0, by rw [eval, eval_or]⟩
  | cons e rest ih =>
    intro pre heq hpre
    obtain ⟨v, ⟨n, hn⟩, ht⟩ := h pre e rest heq env hs ⟨hφ, hpre⟩
    obtain ⟨x, rfl⟩ := hasType_bool.mp ht
    cases x
    · obtain ⟨b, m, hm⟩ := ih (pre ++ [e]) (by simp [heq]) (hpre.snoc ⟨n, hn⟩)
      refine ⟨b, max n m, ?_⟩
      have hm' := eval_mono hO (Int.le_max_right n m) hm
      rw [eval] at hm'
      rw [eval, eval_or, eval_bool_ok.mpr (eval_mono hO (Int.le_max_left n m) hn)]
      simp only [Bool.false_eq_true, dite_false]
      exact hm'
    · exact ⟨true, n, by rw [eval, eval_or, eval_bool_ok.mpr hn]; rfl⟩

/-- An implication under a context, whose conclusion is a Boolean where its premise is true. -/
theorem semTyped_implies (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : SemTypedIn O P Φ Γ a .BooleanType)
    (hb : SemTypedIn O P (fun env => Φ env ∧ Evals O P env a (.BoolV true)) Γ b .BooleanType) :
    SemTypedIn O P Φ Γ (.Implies a b) .BooleanType := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := ha env hs hφ
  obtain ⟨x, rfl⟩ := hasType_bool.mp ht
  cases x
  · obtain ⟨n, hn⟩ := hv
    exact ⟨_, ⟨n, by rw [eval, eval_bool_ok.mpr hn]; rfl⟩, hasType_bool.mpr ⟨_, rfl⟩⟩
  · obtain ⟨w, hw, hwt⟩ := hb env hs ⟨hφ, hv⟩
    obtain ⟨y, rfl⟩ := hasType_bool.mp hwt
    exact ⟨_, evals_implies hO hv hw, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- An integer operation under a context. -/
theorem semTyped_intOp (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (op : Expr → Expr → Expr) (T : Ty) (f : Int → Int → Value)
    (hop : ∀ env i j, Evals O P env a (.IntV i) → Evals O P env b (.IntV j) →
      Evals O P env (op a b) (f i j))
    (hf : ∀ env i j, HasType O P env (f i j) T)
    (ha : SemTypedIn O P Φ Γ a .IntegerType) (hb : SemTypedIn O P Φ Γ b .IntegerType) :
    SemTypedIn O P Φ Γ (op a b) T := by
  intro env hs hφ
  obtain ⟨va, hva, hta⟩ := ha env hs hφ
  obtain ⟨vb, hvb, htb⟩ := hb env hs hφ
  obtain ⟨i, rfl⟩ := hasType_int.mp hta
  obtain ⟨j, rfl⟩ := hasType_int.mp htb
  exact ⟨_, hop env i j hva hvb, hf env i j⟩

theorem semTyped_plus (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : SemTypedIn O P Φ Γ a .IntegerType) (hb : SemTypedIn O P Φ Γ b .IntegerType) :
    SemTypedIn O P Φ Γ (.Plus a b) .IntegerType :=
  semTyped_intOp hO .Plus _ (fun i j => .IntV (i + j)) (fun _ _ _ => evals_plus hO)
    (fun _ i j => hasType_int.mpr ⟨_, rfl⟩) ha hb

theorem semTyped_minus (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : SemTypedIn O P Φ Γ a .IntegerType) (hb : SemTypedIn O P Φ Γ b .IntegerType) :
    SemTypedIn O P Φ Γ (.Minus a b) .IntegerType :=
  semTyped_intOp hO .Minus _ (fun i j => .IntV (i - j)) (fun _ _ _ => evals_minus hO)
    (fun _ i j => hasType_int.mpr ⟨_, rfl⟩) ha hb

theorem semTyped_times (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : SemTypedIn O P Φ Γ a .IntegerType) (hb : SemTypedIn O P Φ Γ b .IntegerType) :
    SemTypedIn O P Φ Γ (.Times a b) .IntegerType :=
  semTyped_intOp hO .Times _ (fun i j => .IntV (i * j)) (fun _ _ _ => evals_times hO)
    (fun _ i j => hasType_int.mpr ⟨_, rfl⟩) ha hb

theorem semTyped_lt (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a b : Expr}
    (ha : SemTypedIn O P Φ Γ a .IntegerType) (hb : SemTypedIn O P Φ Γ b .IntegerType) :
    SemTypedIn O P Φ Γ (.LessThan a b) .BooleanType :=
  semTyped_intOp hO .LessThan _ (fun i j => .BoolV (decide (i < j)))
    (fun _ _ _ => evals_lt hO) (fun _ i j => hasType_bool.mpr ⟨_, rfl⟩) ha hb

theorem semTyped_not (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {a : Expr}
    (ha : SemTypedIn O P Φ Γ a .BooleanType) : SemTypedIn O P Φ Γ (.Not a) .BooleanType := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := ha env hs hφ
  obtain ⟨b, rfl⟩ := hasType_bool.mp ht
  exact ⟨_, evals_not hO hv, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- A contract whose predicate holds, under a context: its body is typed where the predicate
holds. -/
theorem semTyped_contract {Φ Φ' : Env → Prop} {Γ : List (Id × Ty)} {p body e : Expr} {T : Ty}
    (hev : ∀ env r, Evals O P env p (.BoolV true) → Evals O P env body r → Evals O P env e r)
    (hp : ∀ env, Sat O P Γ env → Φ env → Evals O P env p (.BoolV true))
    (hΦ : ∀ env, Φ env → Evals O P env p (.BoolV true) → Φ' env)
    (hb : SemTypedIn O P Φ' Γ body T) : SemTypedIn O P Φ Γ e T := by
  intro env hs hφ
  have hpt := hp env hs hφ
  obtain ⟨r, hr, ht⟩ := hb env hs (hΦ env hφ hpt)
  exact ⟨r, hev env r hpt hr, ht⟩

/-- A postcondition that holds of the body's value, under a context: the value has the
refinement of the postcondition. -/
theorem semTyped_ensuring (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {Φ : Env → Prop} {Γ : List (Id × Ty)}
    {body post : Expr} {res : Id} {T : Ty} (hb : SemTypedIn O P Φ Γ body T)
    (hp : ∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env body v →
      Evals O P (env_bind env res v) post (.BoolV true)) :
    SemTypedIn O P Φ Γ (.Ensuring body res post) (.RefinementType res T post) := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := hb env hs hφ
  have hpv := hp env hs hφ v hv
  exact ⟨v, evals_ensuring hO hv hpv,
    (hasType_refinement hO hV).mpr ⟨ht, (holds_iff hO hV).mpr ⟨_, hpv, rfl⟩⟩⟩

/-- Refinement introduction under a context: the predicate holds of the value, a verification
condition. -/
theorem semTyped_refine (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {x : Id} {A : Ty}
    {p : Expr} (he : SemTypedIn O P Φ Γ e A)
    (hp : ∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env e v →
      Holds O P (env_bind env x v) p) :
    SemTypedIn O P Φ Γ e (.RefinementType x A p) :=
  fun env hs hφ => reduces_refine hO hV (he env hs hφ) (hp env hs hφ)

/-- Refinement elimination under a context. -/
theorem semTyped_unrefine (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {x : Id} {A : Ty}
    {p : Expr} (he : SemTypedIn O P Φ Γ e (.RefinementType x A p)) : SemTypedIn O P Φ Γ e A :=
  fun env hs hφ => reduces_sub (he env hs hφ) (subtype_refinement hO hV)

end

end Stainless.Typing
