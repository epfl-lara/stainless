/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic

/-!
# Tuples and Sigma types

The values of a tuple type are the tuples of values of its component types (`hasType_tuple`),
and those of a Sigma type are the tuples whose components have the types of the parameters and
then the result type, each where the earlier parameters are bound to the earlier components
(`hasType_sigma`, `sigmaHasType_cons`, `sigmaHasType_last`).

The rules: the introduction of tuple and Sigma types (`reduces_tuple`, `reduces_sigma`), of
which SystemFR's pairs are the Sigma types of one parameter (`reduces_pair`), and their
elimination by selection (`reduces_select`, `reduces_first`, `reduces_second`).
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable (O : Oracle) (P : Program)

/-- The values `vs` have the types of the parameters `ps`, and then the type `to`, each where
the earlier parameters are bound to the earlier values. -/
def SigmaHasType (env : Env) (vs : List Value) (ps : List Param) (to : Ty) : Prop :=
  O.DetA (.sigma_has_type P env vs ps to) true

end

section
variable {O : Oracle} {P : Program}

/-! ## The meaning of tuple and Sigma types -/

theorem hasType_tuple (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {ts : List Ty} :
    HasType O P env v (.TupleType ts) ↔ ∃ vs, v = .TupleV vs ∧ HaveTypes O P env vs ts := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try cases this
    exact ⟨_, rfl, (Oracle.fillA_true rfl).mp this⟩
  · rintro ⟨vs, rfl, h⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    exact hqa _ _ h

theorem hasType_sigma (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {ps : List Param} {to : Ty} :
    HasType O P env v (.SigmaType ps to) ↔
      ∃ vs, v = .TupleV vs ∧ SigmaHasType O P env vs ps to := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try cases this
    exact ⟨_, rfl, (Oracle.fillA_true rfl).mp this⟩
  · rintro ⟨vs, rfl, h⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    exact hqa _ _ h

/-- The last component of a value of a Sigma type has the result type. -/
theorem sigmaHasType_last (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {vs : List Value} {to : Ty} :
    SigmaHasType O P env vs [] to ↔ ∃ v, vs = [v] ∧ HasType O P env v to := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases vs with
    | nil => cases this
    | cons v rest =>
      cases rest with
      | nil => exact ⟨v, rfl, (Oracle.fillA_true rfl).mp this⟩
      | cons _ _ => cases this
  · rintro ⟨v, rfl, h⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    exact hqa _ _ h

/-- The first component of a value of a Sigma type has the type of the first parameter, and the
others make a value of the rest of the type, where the parameter is bound to it. -/
theorem sigmaHasType_cons (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {vs : List Value} {x : Id} {t : Ty} {ps : List Param} {to : Ty} :
    SigmaHasType O P env vs (.Param x t :: ps) to ↔
      ∃ v rest, vs = v :: rest ∧ HasType O P env v t ∧
        SigmaHasType O P (env_bind env x v) rest ps to := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases vs with
    | nil => cases this
    | cons v rest =>
      simp only [Bool.and_eq_true, Oracle.fillA_true] at this
      exact ⟨v, rest, rfl, this⟩
  · rintro ⟨v, rest, rfl, h1, h2⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; rfl

/-! ## Evaluation of lists and tuples -/

theorem evalsList_nil {env : Env} : EvalsList O P env [] [] := ⟨0, by rw [eval_list]⟩

theorem evalsList_cons (hO : O.Sound) {env : Env} {e : Expr} {es : List Expr} {v : Value}
    {vs : List Value} (he : Evals O P env e v) (hes : EvalsList O P env es vs) :
    EvalsList O P env (e :: es) (v :: vs) := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨m, hm⟩ := hes
  refine ⟨max n m, ?_⟩
  rw [eval_list, eval_mono hO (Int.le_max_left n m) hn,
    eval_list_mono hO (Int.le_max_right n m) hm]

theorem evals_tuple {env : Env} {es : List Expr} {vs : List Value}
    (h : EvalsList O P env es vs) : Evals O P env (.Tuple es) (.TupleV vs) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [eval, hn]⟩

theorem evals_select {env : Env} {e : Expr} {vs : List Value} {i : Int} {v : Value}
    (h : Evals O P env e (.TupleV vs)) (hi : nth vs i = .Ok v) :
    Evals O P env (.TupleSelect e i) v := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [eval, hn]; exact hi⟩

theorem nth_first {v : Value} {rest : List Value} : nth (v :: rest) 1 = .Ok v := by
  rw [nth]; simp

theorem nth_next {v : Value} {rest : List Value} {i : Nat} :
    nth (v :: rest) (((i + 1 : Nat) : Int) + 1) = nth rest ((i : Int) + 1) := by
  rw [nth, dite_eq_right_of_eq_false (eq_false (by omega))]
  congr 1; omega

theorem nth_second {v w : Value} {rest : List Value} : nth (v :: w :: rest) 2 = .Ok w := by
  rw [nth, dite_eq_right_of_eq_false (eq_false (by omega))]
  exact nth_first

/-- The component of a tuple of values of the types `ts`, at a position of `ts`. -/
theorem haveTypes_nth (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} :
    ∀ {vs : List Value} {ts : List Ty} {i : Nat} {T : Ty},
    HaveTypes O P env vs ts → ts[i]? = some T →
      ∃ v, nth vs ((i : Int) + 1) = .Ok v ∧ HasType O P env v T
  | [], [], _, _, _, hi => by simp at hi
  | [], _ :: _, _, _, h, _ => by
    obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs h
    simp [Oracle.rhsWith] at hqa
  | _ :: _, [], _, _, _, hi => by simp at hi
  | v :: rest, t :: ts, 0, T, h, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨v, by simpa using nth_first, ((haveTypes_cons hO hV).mp h).1⟩
  | v :: rest, t :: ts, i + 1, T, h, hi => by
    rw [nth_next]
    exact haveTypes_nth hO hV ((haveTypes_cons hO hV).mp h).2 (by simpa using hi)

/-! ## Rules -/

/-- Tuple introduction. -/
theorem reduces_tuple (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {es : List Expr} {vs : List Value} {ts : List Ty}
    (hes : EvalsList O P env es vs) (hts : HaveTypes O P env vs ts) :
    Reduces O P env (.Tuple es) (.TupleType ts) :=
  ⟨.TupleV vs, evals_tuple hes, (hasType_tuple hO hV).mpr ⟨vs, rfl, hts⟩⟩

/-- Tuple elimination: the component at a position has the type at that position. Positions
start at one. -/
theorem reduces_select (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {e : Expr} {ts : List Ty} {i : Nat} {T : Ty}
    (he : Reduces O P env e (.TupleType ts)) (hi : ts[i]? = some T) :
    Reduces O P env (.TupleSelect e ((i : Int) + 1)) T := by
  obtain ⟨v, hv, ht⟩ := he
  obtain ⟨vs, rfl, hts⟩ := (hasType_tuple hO hV).mp ht
  obtain ⟨w, hw, hT⟩ := haveTypes_nth hO hV hts hi
  exact ⟨w, evals_select hv hw, hT⟩

/-- Sigma introduction: each component has its type where the earlier parameters are bound to
the earlier components. -/
theorem reduces_sigma (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {es : List Expr} {vs : List Value} {ps : List Param} {to : Ty}
    (hes : EvalsList O P env es vs) (hts : SigmaHasType O P env vs ps to) :
    Reduces O P env (.Tuple es) (.SigmaType ps to) :=
  ⟨.TupleV vs, evals_tuple hes, (hasType_sigma hO hV).mpr ⟨vs, rfl, hts⟩⟩

/-- Pair introduction, SystemFR's rule: the second component has its type where the variable is
bound to the first. -/
theorem reduces_pair (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {a b : Expr} {x : Id} {A B : Ty} {va vb : Value}
    (ha : Evals O P env a va) (hA : HasType O P env va A)
    (hb : Evals O P env b vb) (hB : HasType O P (env_bind env x va) vb B) :
    Reduces O P env (.Tuple [a, b]) (.SigmaType [.Param x A] B) :=
  reduces_sigma hO hV (evalsList_cons hO ha (evalsList_cons hO hb evalsList_nil))
    ((sigmaHasType_cons hO hV).mpr ⟨va, [vb], rfl, hA, (sigmaHasType_last hO hV).mpr ⟨vb, rfl, hB⟩⟩)

/-- First projection, SystemFR's rule. -/
theorem reduces_first (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {e : Expr} {x : Id} {A : Ty} {ps : List Param} {to : Ty}
    (he : Reduces O P env e (.SigmaType (.Param x A :: ps) to)) :
    Reduces O P env (.TupleSelect e 1) A := by
  obtain ⟨v, hv, ht⟩ := he
  obtain ⟨vs, rfl, hts⟩ := (hasType_sigma hO hV).mp ht
  obtain ⟨w, rest, rfl, hA, _⟩ := (sigmaHasType_cons hO hV).mp hts
  exact ⟨w, evals_select hv nth_first, hA⟩

/-- Second projection, SystemFR's rule: the second component has its type where the variable is
bound to the first. -/
theorem reduces_second (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {e : Expr} {x : Id} {A B : Ty}
    (he : Reduces O P env e (.SigmaType [.Param x A] B)) :
    ∃ a r, Evals O P env (.TupleSelect e 1) a ∧ Evals O P env (.TupleSelect e 2) r ∧
      HasType O P env a A ∧ HasType O P (env_bind env x a) r B := by
  obtain ⟨v, hv, ht⟩ := he
  obtain ⟨vs, rfl, hts⟩ := (hasType_sigma hO hV).mp ht
  obtain ⟨w, rest, rfl, hA, hrest⟩ := (sigmaHasType_cons hO hV).mp hts
  obtain ⟨r, rfl, hB⟩ := (sigmaHasType_last hO hV).mp hrest
  exact ⟨w, r, evals_select hv nth_first,
    evals_select hv nth_second, hA, hB⟩

end

end Stainless.Typing
