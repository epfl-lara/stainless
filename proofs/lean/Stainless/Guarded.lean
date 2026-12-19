/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Evaluation with the oracle's answers is evaluation

Evaluation with the oracle's own answers (`eval_with O O.answer`) is evaluation (`eval O`), as in
Inox (`inox/proofs/lean/Inox/Guarded.lean`), with the cases of Stainless's own expressions:
pattern matching, arrays and `choose`.
-/

namespace Stainless.Semantics

/-- Answers that agree on what guarded evaluation consults. -/
def AgreeGuard (qa qa' : Question → Bool) : Prop :=
  (∀ P env p, qa (.assumption_holds P env p) = qa' (.assumption_holds P env p)) ∧
    (∀ P env p, qa (.assumption_fails P env p) = qa' (.assumption_fails P env p))


section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_congr (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f tps tenv vs = call_with O qa' P g n f tps tenv vs := by
  rw [call_with, call_with]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_congr (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O qa P g n f vs = apply_with O qa' P g n f vs := by
  rw [apply_with.eq_def, apply_with.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_with_congr (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O qa P g n env c tps vs = construct_with O qa' P g n env c tps vs := by
  rw [construct_with, construct_with]
  simp only [call_with_congr hpred]


theorem eval_list_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es
  | [], _, env => by rw [eval_list_with, eval_list_with]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with, H e (by simp) env,
      eval_list_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e := by rw [eval_bool_with, eval_bool_with, H]

theorem eval_int_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e := by rw [eval_int_with, eval_int_with, H]

theorem eval_rm_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e := by rw [eval_rm_with, eval_rm_with, H]

theorem eval_string_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e := by rw [eval_string_with, eval_string_with, H]

theorem eval_set_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e := by rw [eval_set_with, eval_set_with, H]

theorem eval_bag_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e := by rw [eval_bag_with, eval_bag_with, H]

theorem eval_and_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es
  | [], _, env => by rw [eval_and_with, eval_and_with]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with, eval_bool_with_congr (H e (by simp)) env,
      eval_and_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_congr : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es
  | [], _, env => by rw [eval_or_with, eval_or_with]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with, eval_bool_with_congr (H e (by simp)) env,
      eval_or_with_congr es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_congr : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
      (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c)) →
    ∀ env acc, eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with, hk.1, eval_int_with_congr hk.2]
    simp only [eval_bag_entries_with_congr es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_congr : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
      (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c)) →
    ∀ env acc, eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with, hk.1, hk.2]
    simp only [eval_map_entries_with_congr es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_array_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_array_with O qa P g n env e = eval_array_with O qa' P g n env e := by rw [eval_array_with, eval_array_with, H]

theorem eval_index_with_congr {e : Expr} (H : ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) (env : Env) :
    eval_index_with O qa P g n env e = eval_index_with O qa' P g n env e := by rw [eval_index_with, eval_index_with, H]

theorem eval_entries_with_congr : ∀ (es : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e) →
    ∀ env, eval_entries_with O qa P g n env es = eval_entries_with O qa' P g n env es
  | [], _, env => by rw [eval_entries_with, eval_entries_with]
  | .ArrayEntry i e :: es, H, env => by
    rw [eval_entries_with, eval_entries_with, H i e (by simp) env,
      eval_entries_with_congr es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) env]

set_option maxHeartbeats 1000000 in
/-- Answers that agree on what guarded evaluation consults match patterns alike, for the patterns whose
expressions are smaller than `s`. -/
theorem patterns_with_congr_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      match_pattern_with O qa P g n env v p = match_pattern_with O qa' P g n env v p) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      match_any_with O qa P g n env v ps = match_any_with O qa' P g n env v ps) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      match_patterns_with O qa P g n env vs ps = match_patterns_with O qa' P g n env vs ps)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_with_congr_k s ih hpred k
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e :=
      fun e he => eval_bool_with_congr (ih e he)
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es := fun es hes =>
      eval_list_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def] <;>
        simp (disch := omega) only [hp, ha, hps, ih, hb, hL, call_with_congr hpred]
    · cases ps with
      | nil => rw [match_any_with, match_any_with]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any_with, hp p (by omega) (by omega) env v,
          ha rest (by omega) (by omega) env v]
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns_with.eq_def]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns_with.eq_def]
        simp (disch := omega) only [hp, hps]

theorem pattern_with_congr (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    match_pattern_with O qa P g n env v p = match_pattern_with O qa' P g n env v p :=
  (patterns_with_congr_k s ih hpred (sizeOf p + 1)).1 p (by omega) hs env v

theorem cases_with_congr (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e)
    (none : Result Value) :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      eval_cases_with O qa P g n env v cs none = eval_cases_with O qa' P g n env v cs none
  | [], _, env, v => by rw [eval_cases_with, eval_cases_with]
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases_with, eval_cases_with, pattern_with_congr s ih hpred pat (by omega) env v,
      cases_with_congr s ih hpred none rest (by omega) env v]
    cases gd with
    | none => simp (disch := omega) only [ih]
    | some e =>
      simp only [Option.some.sizeOf_spec] at hs
      simp (disch := omega) only [ih, eval_bool_with_congr (ih e (by omega))]

/-- One step of the induction on the fuel. -/
theorem eval_with_congr_step (hg : g = true → AgreeGuard qa qa')
    (hpred : 0 < n → ∀ env e, eval_with O qa P g (n - 1) env e = eval_with O qa' P g (n - 1) env e) :
    ∀ e env, eval_with O qa P g n env e = eval_with O qa' P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O qa P g n env es = eval_list_with O qa' P g n env es := fun es hes =>
      eval_list_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O qa P g n env es = eval_and_with O qa' P g n env es := fun es hes =>
      eval_and_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O qa P g n env es = eval_or_with O qa' P g n env es := fun es hes =>
      eval_or_with_congr es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O qa P g n env k = eval_with O qa' P g n env k) ∧
          (∀ env, eval_with O qa P g n env c = eval_with O qa' P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O qa P g n env acc es = eval_bag_entries_with O qa' P g n env acc es := fun es hes =>
      eval_bag_entries_with_congr es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O qa P g n env acc es = eval_map_entries_with O qa' P g n env acc es := fun es hes =>
      eval_map_entries_with_congr es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O qa P g n env e = eval_bool_with O qa' P g n env e :=
      fun e he => eval_bool_with_congr (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O qa P g n env e = eval_int_with O qa' P g n env e :=
      fun e he => eval_int_with_congr (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O qa P g n env e = eval_rm_with O qa' P g n env e :=
      fun e he => eval_rm_with_congr (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O qa P g n env e = eval_string_with O qa' P g n env e :=
      fun e he => eval_string_with_congr (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O qa P g n env e = eval_set_with O qa' P g n env e :=
      fun e he => eval_set_with_congr (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O qa P g n env e = eval_bag_with O qa' P g n env e :=
      fun e he => eval_bag_with_congr (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O qa P g n env e = eval_with O qa' P g n env e := ih
    have harr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_array_with O qa P g n env e = eval_array_with O qa' P g n env e :=
      fun e he => eval_array_with_congr (ih e he)
    have hidx : ∀ e : Expr, sizeOf e < s → ∀ env, eval_index_with O qa P g n env e = eval_index_with O qa' P g n env e :=
      fun e he => eval_index_with_congr (ih e he)
    have hent : ∀ es : List ArrayEntry, sizeOf es < s → ∀ env,
        eval_entries_with O qa P g n env es = eval_entries_with O qa' P g n env es := fun es hes =>
      eval_entries_with_congr es fun i e hm => ih e (by
        have := List.sizeOf_lt_of_mem hm; simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
    have hcs : ∀ cs : List MatchCase, sizeOf cs < s → ∀ none env v,
        eval_cases_with O qa P g n env v cs none = eval_cases_with O qa' P g n env v cs none :=
      fun cs hcs none env v => cases_with_congr s ih hpred none cs hcs env v
    cases e <;> simp at hs <;> rw [eval_with, eval_with] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg, harr, hidx, hent, hcs,
        call_with_congr hpred, apply_with_congr hpred, construct_with_congr hpred]
    case PropAssume p b =>
      split
      · next hg' => simp only [(hg hg').1, (hg hg').2]
      · rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    all_goals (split <;> first | rfl | (split; rfl; simp only [hpred (by omega)]))

end


theorem eval_with_congr_k {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O qa P g n env e = eval_with O qa' P g n env e
  | 0, _, hk => fun env e => eval_with_congr_step hg (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_congr_step hg (fun _ =>
    eval_with_congr_k hg k (n - 1) (by omega)) e env

/-- Answers that agree on `holds` and `fails` give the same evaluation. -/
theorem eval_with_congr {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (env : Env) (e : Expr) :
    eval_with O qa P g n env e = eval_with O qa' P g n env e :=
  eval_with_congr_k hg _ n (Nat.le_refl _) env e

theorem call_with_congr' {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with O qa P g n f tps tenv vs = call_with O qa' P g n f tps tenv vs :=
  call_with_congr (fun _ => eval_with_congr hg _) f tps tenv vs

theorem apply_with_congr' {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hg : g = true → AgreeGuard qa qa') (n : Int) (f : Value) (vs : List Value) :
    apply_with O qa P g n f vs = apply_with O qa' P g n f vs :=
  apply_with_congr (fun _ => eval_with_congr hg _) f vs

/-- Unguarded evaluation reads no answer. -/
theorem eval_with_unguarded {O : Oracle} (qa qa' : Question → Bool) (P : Program) (n : Int)
    (env : Env) (e : Expr) : eval_with O qa P false n env e = eval_with O qa' P false n env e :=
  eval_with_congr (O := O) (P := P) (g := false) (fun h => Bool.noConfusion h) n env e


/-! ## Evaluation reads no answer of the oracle's own -/

section
variable {O : Oracle} {qb : Question → Bool}
@[simp] theorem withAnswers_resolve_all : (O.withAnswers qb).resolve_all = O.resolve_all := rfl
@[simp] theorem withAnswers_resolve : (O.withAnswers qb).resolve = O.resolve := rfl
@[simp] theorem withAnswers_value_eq : (O.withAnswers qb).value_eq = O.value_eq := rfl
@[simp] theorem withAnswers_set_contains : (O.withAnswers qb).set_contains = O.set_contains := rfl
@[simp] theorem withAnswers_subset : (O.withAnswers qb).subset = O.subset := rfl
@[simp] theorem withAnswers_bag_get : (O.withAnswers qb).bag_get = O.bag_get := rfl
@[simp] theorem withAnswers_map_get : (O.withAnswers qb).map_get = O.map_get := rfl
@[simp] theorem withAnswers_set_insert : set_insert (O.withAnswers qb) = set_insert O := by
  funext P fuel xs v; simp only [set_insert, withAnswers_set_contains]
@[simp] theorem withAnswers_set_insert_all : set_insert_all (O.withAnswers qb) = set_insert_all O := by
  funext P fuel xs vs
  induction vs generalizing xs with
  | nil => simp only [set_insert_all]
  | cons v rest ih => simp only [set_insert_all, withAnswers_set_insert, ih]
@[simp] theorem withAnswers_set_filter : set_filter (O.withAnswers qb) = set_filter O := by
  funext P fuel xs ys keep
  induction xs with
  | nil => simp only [set_filter]
  | cons x rest ih => simp only [set_filter, withAnswers_set_contains, ih]
@[simp] theorem withAnswers_bag_remove : bag_remove (O.withAnswers qb) = bag_remove O := by
  funext P fuel xs v
  induction xs with
  | nil => simp only [bag_remove]
  | cons e rest ih => cases e; simp only [bag_remove, withAnswers_value_eq, ih]
@[simp] theorem withAnswers_bag_set : bag_set (O.withAnswers qb) = bag_set O := by
  funext P fuel xs v n; simp only [bag_set, withAnswers_bag_remove]
@[simp] theorem withAnswers_bag_merge : bag_merge (O.withAnswers qb) = bag_merge O := by
  funext P fuel op acc xs ys
  induction xs generalizing acc with
  | nil => simp only [bag_merge]
  | cons e rest ih => cases e; simp only [bag_merge, withAnswers_bag_get, withAnswers_bag_set, ih]
@[simp] theorem withAnswers_bag_add_all : bag_add_all (O.withAnswers qb) = bag_add_all O := by
  funext P fuel acc xs
  induction xs generalizing acc with
  | nil => simp only [bag_add_all]
  | cons e rest ih => cases e; simp only [bag_add_all, withAnswers_bag_get, withAnswers_bag_set, ih]
@[simp] theorem withAnswers_map_remove : map_remove (O.withAnswers qb) = map_remove O := by
  funext P fuel xs k
  induction xs with
  | nil => simp only [map_remove]
  | cons e rest ih => cases e; simp only [map_remove, withAnswers_value_eq, ih]
@[simp] theorem withAnswers_map_put : map_put (O.withAnswers qb) = map_put O := by
  funext P fuel xs k v; simp only [map_put, withAnswers_map_remove]
@[simp] theorem withAnswers_map_without : map_without (O.withAnswers qb) = map_without O := by
  funext P fuel xs ks
  induction xs with
  | nil => simp only [map_without]
  | cons e rest ih => cases e; simp only [map_without, withAnswers_set_contains, ih]
@[simp] theorem withAnswers_map_take : map_take (O.withAnswers qb) = map_take O := by
  funext P fuel acc ks xs d
  induction ks generalizing acc with
  | nil => simp only [map_take]
  | cons k rest ih => simp only [map_take, withAnswers_map_get, withAnswers_map_put, ih]
end

section
variable {O : Oracle} {qa qb : Question → Bool} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_wa (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with (O.withAnswers qb) qa P g n f tps tenv vs = call_with O qa P g n f tps tenv vs := by
  rw [call_with, call_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  split
  · first | rfl | simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without]
  · next hn => simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, hpred (by omega)]

theorem apply_with_wa (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with (O.withAnswers qb) qa P g n f vs = apply_with O qa P g n f vs := by
  rw [apply_with.eq_def, apply_with.eq_def] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  split
  · split
    · first | rfl | simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without]
    · next hn => simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, hpred (by omega)]
  · first | rfl | simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without]

theorem construct_with_wa (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with (O.withAnswers qb) qa P g n env c tps vs = construct_with O qa P g n env c tps vs := by
  rw [construct_with, construct_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, call_with_wa hpred]


theorem eval_list_with_wa : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) →
    ∀ env, eval_list_with (O.withAnswers qb) qa P g n env es = eval_list_with O qa P g n env es
  | [], _, env => by rw [eval_list_with, eval_list_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with, H e (by simp) env,
      eval_list_with_wa es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_bool_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_bool_with (O.withAnswers qb) qa P g n env e = eval_bool_with O qa P g n env e := by rw [eval_bool_with, eval_bool_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_int_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_int_with (O.withAnswers qb) qa P g n env e = eval_int_with O qa P g n env e := by rw [eval_int_with, eval_int_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_rm_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_rm_with (O.withAnswers qb) qa P g n env e = eval_rm_with O qa P g n env e := by rw [eval_rm_with, eval_rm_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_string_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_string_with (O.withAnswers qb) qa P g n env e = eval_string_with O qa P g n env e := by rw [eval_string_with, eval_string_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_set_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_set_with (O.withAnswers qb) qa P g n env e = eval_set_with O qa P g n env e := by rw [eval_set_with, eval_set_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_bag_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_bag_with (O.withAnswers qb) qa P g n env e = eval_bag_with O qa P g n env e := by rw [eval_bag_with, eval_bag_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_and_with_wa : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) →
    ∀ env, eval_and_with (O.withAnswers qb) qa P g n env es = eval_and_with O qa P g n env es
  | [], _, env => by rw [eval_and_with, eval_and_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with, eval_bool_with_wa (H e (by simp)) env,
      eval_and_with_wa es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_or_with_wa : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) →
    ∀ env, eval_or_with (O.withAnswers qb) qa P g n env es = eval_or_with O qa P g n env es
  | [], _, env => by rw [eval_or_with, eval_or_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with, eval_bool_with_wa (H e (by simp)) env,
      eval_or_with_wa es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_bag_entries_with_wa : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with (O.withAnswers qb) qa P g n env k = eval_with O qa P g n env k) ∧
      (∀ env, eval_with (O.withAnswers qb) qa P g n env c = eval_with O qa P g n env c)) →
    ∀ env acc, eval_bag_entries_with (O.withAnswers qb) qa P g n env acc es = eval_bag_entries_with O qa P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with, hk.1, eval_int_with_wa hk.2] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
    simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, eval_bag_entries_with_wa es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_wa : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with (O.withAnswers qb) qa P g n env k = eval_with O qa P g n env k) ∧
      (∀ env, eval_with (O.withAnswers qb) qa P g n env c = eval_with O qa P g n env c)) →
    ∀ env acc, eval_map_entries_with (O.withAnswers qb) qa P g n env acc es = eval_map_entries_with O qa P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with, hk.1, hk.2] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
    simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, eval_map_entries_with_wa es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_array_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_array_with (O.withAnswers qb) qa P g n env e = eval_array_with O qa P g n env e := by rw [eval_array_with, eval_array_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_index_with_wa {e : Expr} (H : ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) (env : Env) :
    eval_index_with (O.withAnswers qb) qa P g n env e = eval_index_with O qa P g n env e := by rw [eval_index_with, eval_index_with, H] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

theorem eval_entries_with_wa : ∀ (es : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e) →
    ∀ env, eval_entries_with (O.withAnswers qb) qa P g n env es = eval_entries_with O qa P g n env es
  | [], _, env => by rw [eval_entries_with, eval_entries_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | .ArrayEntry i e :: es, H, env => by
    rw [eval_entries_with, eval_entries_with, H i e (by simp) env,
      eval_entries_with_wa es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) env] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])

set_option maxHeartbeats 1000000 in
/-- Answers that agree on what guarded evaluation consults match patterns alike, for the patterns whose
expressions are smaller than `s`. -/
theorem patterns_with_wa_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      match_pattern_with (O.withAnswers qb) qa P g n env v p = match_pattern_with O qa P g n env v p) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      match_any_with (O.withAnswers qb) qa P g n env v ps = match_any_with O qa P g n env v ps) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      match_patterns_with (O.withAnswers qb) qa P g n env vs ps = match_patterns_with O qa P g n env vs ps)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_with_wa_k s ih hpred k
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_bool_with (O.withAnswers qb) qa P g n env e = eval_bool_with O qa P g n env e :=
      fun e he => eval_bool_with_wa (ih e he)
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with (O.withAnswers qb) qa P g n env es = eval_list_with O qa P g n env es := fun es hes =>
      eval_list_with_wa es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def] <;>
        simp (disch := omega) only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, hp, ha, hps, ih, hb, hL, call_with_wa hpred]
    · cases ps with
      | nil => rw [match_any_with, match_any_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
      | cons p rest =>
        simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any_with, hp p (by omega) (by omega) env v,
          ha rest (by omega) (by omega) env v] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns_with.eq_def] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
      | cons p rest =>
        simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns_with.eq_def] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
        simp (disch := omega) only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, hp, hps]

theorem pattern_with_wa (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e)
    (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    match_pattern_with (O.withAnswers qb) qa P g n env v p = match_pattern_with O qa P g n env v p :=
  (patterns_with_wa_k s ih hpred (sizeOf p + 1)).1 p (by omega) hs env v

theorem cases_with_wa (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e)
    (none : Result Value) :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      eval_cases_with (O.withAnswers qb) qa P g n env v cs none = eval_cases_with O qa P g n env v cs none
  | [], _, env, v => by rw [eval_cases_with, eval_cases_with] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases_with, eval_cases_with, pattern_with_wa s ih hpred pat (by omega) env v,
      cases_with_wa s ih hpred none rest (by omega) env v] <;> (try simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without])
    cases gd with
    | none => simp (disch := omega) only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, ih]
    | some e =>
      simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, Option.some.sizeOf_spec] at hs
      simp (disch := omega) only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, ih, eval_bool_with_wa (ih e (by omega))]

/-- One step of the induction on the fuel. -/
theorem eval_with_wa_step (hpred : 0 < n → ∀ env e, eval_with (O.withAnswers qb) qa P g (n - 1) env e = eval_with O qa P g (n - 1) env e) :
    ∀ e env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with (O.withAnswers qb) qa P g n env es = eval_list_with O qa P g n env es := fun es hes =>
      eval_list_with_wa es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with (O.withAnswers qb) qa P g n env es = eval_and_with O qa P g n env es := fun es hes =>
      eval_and_with_wa es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with (O.withAnswers qb) qa P g n env es = eval_or_with O qa P g n env es := fun es hes =>
      eval_or_with_wa es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with (O.withAnswers qb) qa P g n env k = eval_with O qa P g n env k) ∧
          (∀ env, eval_with (O.withAnswers qb) qa P g n env c = eval_with O qa P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with (O.withAnswers qb) qa P g n env acc es = eval_bag_entries_with O qa P g n env acc es := fun es hes =>
      eval_bag_entries_with_wa es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with (O.withAnswers qb) qa P g n env acc es = eval_map_entries_with O qa P g n env acc es := fun es hes =>
      eval_map_entries_with_wa es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with (O.withAnswers qb) qa P g n env e = eval_bool_with O qa P g n env e :=
      fun e he => eval_bool_with_wa (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with (O.withAnswers qb) qa P g n env e = eval_int_with O qa P g n env e :=
      fun e he => eval_int_with_wa (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with (O.withAnswers qb) qa P g n env e = eval_rm_with O qa P g n env e :=
      fun e he => eval_rm_with_wa (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with (O.withAnswers qb) qa P g n env e = eval_string_with O qa P g n env e :=
      fun e he => eval_string_with_wa (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with (O.withAnswers qb) qa P g n env e = eval_set_with O qa P g n env e :=
      fun e he => eval_set_with_wa (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with (O.withAnswers qb) qa P g n env e = eval_bag_with O qa P g n env e :=
      fun e he => eval_bag_with_wa (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e := ih
    have harr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_array_with (O.withAnswers qb) qa P g n env e = eval_array_with O qa P g n env e :=
      fun e he => eval_array_with_wa (ih e he)
    have hidx : ∀ e : Expr, sizeOf e < s → ∀ env, eval_index_with (O.withAnswers qb) qa P g n env e = eval_index_with O qa P g n env e :=
      fun e he => eval_index_with_wa (ih e he)
    have hent : ∀ es : List ArrayEntry, sizeOf es < s → ∀ env,
        eval_entries_with (O.withAnswers qb) qa P g n env es = eval_entries_with O qa P g n env es := fun es hes =>
      eval_entries_with_wa es fun i e hm => ih e (by
        have := List.sizeOf_lt_of_mem hm; simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
    have hcs : ∀ cs : List MatchCase, sizeOf cs < s → ∀ none env v,
        eval_cases_with (O.withAnswers qb) qa P g n env v cs none = eval_cases_with O qa P g n env v cs none :=
      fun cs hcs none env v => cases_with_wa s ih hpred none cs hcs env v
    cases e <;> simp at hs <;> rw [eval_with, eval_with] <;>
      simp (disch := omega) only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg, harr, hidx, hent, hcs,
        call_with_wa hpred, apply_with_wa hpred, construct_with_wa hpred]
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    all_goals (split <;> first | rfl | (split; rfl; simp only [withAnswers_resolve_all, withAnswers_resolve, withAnswers_value_eq, withAnswers_set_contains, withAnswers_subset, withAnswers_bag_get, withAnswers_map_get, withAnswers_bag_add_all, withAnswers_bag_merge, withAnswers_bag_set, withAnswers_map_put, withAnswers_map_take, withAnswers_set_filter, withAnswers_set_insert, withAnswers_set_insert_all, withAnswers_map_remove, withAnswers_map_without, hpred (by omega)]))

end


theorem eval_with_wa_k {O : Oracle} {qa qb : Question → Bool} {P : Program} {g : Bool}
    : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e
  | 0, _, hk => fun env e => eval_with_wa_step (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_wa_step (fun _ =>
    eval_with_wa_k k (n - 1) (by omega)) e env

/-- Answers that agree on `holds` and `fails` give the same evaluation. -/
theorem eval_with_wa {O : Oracle} {qa qb : Question → Bool} {P : Program} {g : Bool}
    (n : Int) (env : Env) (e : Expr) :
    eval_with (O.withAnswers qb) qa P g n env e = eval_with O qa P g n env e :=
  eval_with_wa_k _ n (Nat.le_refl _) env e

theorem call_with_wa' {O : Oracle} {qa qb : Question → Bool} {P : Program} {g : Bool}
    (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with (O.withAnswers qb) qa P g n f tps tenv vs = call_with O qa P g n f tps tenv vs :=
  call_with_wa (fun _ => eval_with_wa _) f tps tenv vs

theorem apply_with_wa' {O : Oracle} {qa qb : Question → Bool} {P : Program} {g : Bool}
    (n : Int) (f : Value) (vs : List Value) :
    apply_with (O.withAnswers qb) qa P g n f vs = apply_with O qa P g n f vs :=
  apply_with_wa (fun _ => eval_with_wa _) f vs


/-! ## More `true` answers keep every value -/

/-- Every value that `r` finds, `r'` finds. -/
def OkLe {α : Type} (r r' : Result α) : Prop := ∀ v, r = .Ok v → r' = .Ok v

theorem OkLe.refl {α : Type} (r : Result α) : OkLe r r := fun _ h => h
theorem OkLe.stuck {α : Type} (r' : Result α) : OkLe .Stuck r' := fun _ h => nomatch h
theorem OkLe.oof {α : Type} (r' : Result α) : OkLe .OutOfFuel r' := fun _ h => nomatch h

macro "ok_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact OkLe.stuck _
  | exact OkLe.oof _
  | (rw [$h _ heq]; dsimp only)))

section
variable {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool} {n : Int}

theorem call_with_mono (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    OkLe (call_with O qa P g n f tps tenv vs) (call_with O qa' P g n f tps tenv vs) := by
  rw [call_with, call_with]
  split
  · exact OkLe.refl _
  · next hn =>
    repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | exact hpred (by omega) _ _ | split)

theorem apply_with_mono (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (f : Value) (vs : List Value) : OkLe (apply_with O qa P g n f vs) (apply_with O qa' P g n f vs) := by
  rw [apply_with.eq_def, apply_with.eq_def]
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | exact hpred (by omega) _ _ | split)

theorem construct_with_mono (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    OkLe (construct_with O qa P g n env c tps vs) (construct_with O qa' P g n env c tps vs) := by
  rw [construct_with, construct_with]
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _ | ok_step (call_with_mono hpred _ _ _ _) | split)

theorem eval_list_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_list_with O qa P g n env es) (eval_list_with O qa' P g n env es)
  | [], _, env => by rw [eval_list_with, eval_list_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_list_with, eval_list_with]
    ok_step (H e (by simp) env)
    ok_step (eval_list_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env)
    exact OkLe.refl _

theorem eval_bool_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_bool_with O qa P g n env e) (eval_bool_with O qa' P g n env e) := by
  rw [eval_bool_with, eval_bool_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_int_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_int_with O qa P g n env e) (eval_int_with O qa' P g n env e) := by
  rw [eval_int_with, eval_int_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_rm_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_rm_with O qa P g n env e) (eval_rm_with O qa' P g n env e) := by
  rw [eval_rm_with, eval_rm_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_string_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_string_with O qa P g n env e) (eval_string_with O qa' P g n env e) := by
  rw [eval_string_with, eval_string_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_set_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_set_with O qa P g n env e) (eval_set_with O qa' P g n env e) := by
  rw [eval_set_with, eval_set_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_bag_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_bag_with O qa P g n env e) (eval_bag_with O qa' P g n env e) := by
  rw [eval_bag_with, eval_bag_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_and_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_and_with O qa P g n env es) (eval_and_with O qa' P g n env es)
  | [], _, env => by rw [eval_and_with, eval_and_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_and_with, eval_and_with]
    ok_step (eval_bool_with_mono (H e (by simp)) env)
    split
    · exact eval_and_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env
    · exact OkLe.refl _

theorem eval_or_with_mono : ∀ (es : List Expr),
    (∀ e ∈ es, ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_or_with O qa P g n env es) (eval_or_with O qa' P g n env es)
  | [], _, env => by rw [eval_or_with, eval_or_with]; exact OkLe.refl _
  | e :: es, H, env => by
    rw [eval_or_with, eval_or_with]
    ok_step (eval_bool_with_mono (H e (by simp)) env)
    split
    · exact OkLe.refl _
    · exact eval_or_with_mono es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env

theorem eval_bag_entries_with_mono : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
      (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c))) →
    ∀ env acc, OkLe (eval_bag_entries_with O qa P g n env acc es)
      (eval_bag_entries_with O qa' P g n env acc es)
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries_with]; exact OkLe.refl _
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries_with]
    ok_step (hk.1 env)
    ok_step (eval_int_with_mono hk.2 env)
    split <;> first | exact OkLe.stuck _ | exact OkLe.oof _ | exact eval_bag_entries_with_mono es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) _ _

theorem eval_map_entries_with_mono : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es →
      (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
      (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c))) →
    ∀ env acc, OkLe (eval_map_entries_with O qa P g n env acc es)
      (eval_map_entries_with O qa' P g n env acc es)
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries_with]; exact OkLe.refl _
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries_with]
    ok_step (hk.1 env)
    ok_step (hk.2 env)
    split <;> first | exact OkLe.stuck _ | exact OkLe.oof _ | exact eval_map_entries_with_mono es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) _ _

theorem eval_array_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_array_with O qa P g n env e) (eval_array_with O qa' P g n env e) := by
  rw [eval_array_with, eval_array_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_index_with_mono {e : Expr}
    (H : ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) (env : Env) :
    OkLe (eval_index_with O qa P g n env e) (eval_index_with O qa' P g n env e) := by
  rw [eval_index_with, eval_index_with]; ok_step (H env)
  repeat' (first | exact OkLe.refl _ | exact OkLe.stuck _ | split)

theorem eval_entries_with_mono : ∀ (es : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ env,
      OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)) →
    ∀ env, OkLe (eval_entries_with O qa P g n env es) (eval_entries_with O qa' P g n env es)
  | [], _, env => by rw [eval_entries_with, eval_entries_with]; exact OkLe.refl _
  | .ArrayEntry i e :: es, H, env => by
    rw [eval_entries_with, eval_entries_with]
    ok_step (H i e (by simp) env)
    ok_step (eval_entries_with_mono es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) env)
    exact OkLe.refl _

set_option maxHeartbeats 1000000 in
/-- Answers with more `true` keep every match of a pattern whose expressions are smaller than
`s`. -/
theorem patterns_with_mono_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e))
    (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e)) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      OkLe (match_pattern_with O qa P g n env v p) (match_pattern_with O qa' P g n env v p)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      OkLe (match_any_with O qa P g n env v ps) (match_any_with O qa' P g n env v ps)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      OkLe (match_patterns_with O qa P g n env vs ps) (match_patterns_with O qa' P g n env vs ps))
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_with_mono_k s ih hpred k
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def] <;> (try dsimp only) <;>
        repeat' (first
          | exact OkLe.refl _
          | exact OkLe.stuck _
          | exact OkLe.oof _
          | ok_step (hps _ (by omega) (by omega) _ _)
          | ok_step (ha _ (by omega) (by omega) _ _)
          | ok_step (hp _ (by omega) (by omega) _ _)
          | ok_step (ih _ (by omega) _)
          | ok_step (eval_bool_with_mono (ih _ (by omega)) _)
          | ok_step (eval_list_with_mono _ (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)) _)
          | ok_step (call_with_mono hpred _ _ _ _)
          | split)
    · cases ps with
      | nil => rw [match_any_with, match_any_with]; exact OkLe.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any_with]
        ok_step (hp p (by omega) (by omega) env v)
        split
        · exact ha rest (by omega) (by omega) env v
        · exact OkLe.refl _
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns_with.eq_def]; exact OkLe.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns_with.eq_def]; dsimp only
        split
        · exact OkLe.refl _
        · ok_step (hp p (by omega) (by omega) env _)
          split
          · exact OkLe.refl _
          · ok_step (hps rest (by omega) (by omega) env _)
            exact OkLe.refl _

theorem cases_with_mono (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e))
    (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e))
    {none none' : Result Value} (hnone : OkLe none none') :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      OkLe (eval_cases_with O qa P g n env v cs none) (eval_cases_with O qa' P g n env v cs none')
  | [], _, env, v => by rw [eval_cases_with, eval_cases_with]; exact hnone
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases_with, eval_cases_with]
    ok_step ((patterns_with_mono_k s ih hpred (sizeOf pat + 1)).1 pat (by omega) (by omega) env v)
    split
    · exact cases_with_mono s ih hpred hnone rest (by omega) env v
    · split
      cases gd with
      | none => exact ih rhs (by omega) _
      | some e =>
        simp only [Option.some.sizeOf_spec] at hs
        dsimp only
        ok_step (eval_bool_with_mono (ih e (by omega)) _)
        split
        · exact ih rhs (by omega) _
        · exact cases_with_mono s ih hpred hnone rest (by omega) _ v

set_option maxHeartbeats 4000000 in
/-- One step of the induction on the fuel. -/
theorem eval_with_mono_step (hm : ∀ q, qa q = true → qa' q = true)
    (hpred : 0 < n → ∀ env e,
      OkLe (eval_with O qa P g (n - 1) env e) (eval_with O qa' P g (n - 1) env e)) :
    ∀ e env, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env,
      OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_list_with O qa P g n env es) (eval_list_with O qa' P g n env es) := fun es hes =>
      eval_list_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_and_with O qa P g n env es) (eval_and_with O qa' P g n env es) := fun es hes =>
      eval_and_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        OkLe (eval_or_with O qa P g n env es) (eval_or_with O qa' P g n env es) := fun es hes =>
      eval_or_with_mono es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, OkLe (eval_with O qa P g n env k) (eval_with O qa' P g n env k)) ∧
          (∀ env, OkLe (eval_with O qa P g n env c) (eval_with O qa' P g n env c)) :=
      fun es hes k c hm => by
        have := List.sizeOf_lt_of_mem hm
        simp only [ExprPair.ExprPair.sizeOf_spec] at this
        exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        OkLe (eval_bag_entries_with O qa P g n env acc es)
          (eval_bag_entries_with O qa' P g n env acc es) := fun es hes =>
      eval_bag_entries_with_mono es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        OkLe (eval_map_entries_with O qa P g n env acc es)
          (eval_map_entries_with O qa' P g n env acc es) := fun es hes =>
      eval_map_entries_with_mono es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_bool_with O qa P g n env e) (eval_bool_with O qa' P g n env e) :=
      fun e he => eval_bool_with_mono (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_int_with O qa P g n env e) (eval_int_with O qa' P g n env e) :=
      fun e he => eval_int_with_mono (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_rm_with O qa P g n env e) (eval_rm_with O qa' P g n env e) :=
      fun e he => eval_rm_with_mono (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_string_with O qa P g n env e) (eval_string_with O qa' P g n env e) :=
      fun e he => eval_string_with_mono (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_set_with O qa P g n env e) (eval_set_with O qa' P g n env e) :=
      fun e he => eval_set_with_mono (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_bag_with O qa P g n env e) (eval_bag_with O qa' P g n env e) :=
      fun e he => eval_bag_with_mono (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e) := ih
    have harr : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_array_with O qa P g n env e) (eval_array_with O qa' P g n env e) :=
      fun e he => eval_array_with_mono (ih e he)
    have hidx : ∀ e : Expr, sizeOf e < s → ∀ env,
        OkLe (eval_index_with O qa P g n env e) (eval_index_with O qa' P g n env e) :=
      fun e he => eval_index_with_mono (ih e he)
    have hent : ∀ es : List ArrayEntry, sizeOf es < s → ∀ env,
        OkLe (eval_entries_with O qa P g n env es) (eval_entries_with O qa' P g n env es) := fun es hes =>
      eval_entries_with_mono es fun i e hm => ih e (by
        have := List.sizeOf_lt_of_mem hm; simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
    have hcs : ∀ cs : List MatchCase, sizeOf cs < s → ∀ {none none' : Result Value}, OkLe none none' → ∀ env v,
        OkLe (eval_cases_with O qa P g n env v cs none) (eval_cases_with O qa' P g n env v cs none') :=
      fun cs hcs _ _ hn env v => cases_with_mono s ih hpred hn cs hcs env v
    cases e <;> simp at hs <;> rw [eval_with, eval_with]
    case PropAssume p b =>
      split
      · split
        · next hh => rw [dif_pos (hm _ hh)]; exact he _ (by omega) _
        · split
          · exact OkLe.stuck _
          · exact OkLe.oof _
      · exact he _ (by omega) _
    all_goals repeat' (first
      | exact OkLe.refl _ | exact OkLe.stuck _ | exact OkLe.oof _
      | exact he _ (by omega) _ | exact hA _ (by omega) _ | exact hO _ (by omega) _
      | exact hpred (by omega) _ _
      | exact call_with_mono hpred _ _ _ _ | exact apply_with_mono hpred _ _
      | exact construct_with_mono hpred _ _ _ _
      | ok_step (he _ (by omega) _) | ok_step (hL _ (by omega) _) | ok_step (hb _ (by omega) _)
      | ok_step (hi _ (by omega) _) | ok_step (hr _ (by omega) _) | ok_step (hst _ (by omega) _)
      | ok_step (hse _ (by omega) _) | ok_step (hbg _ (by omega) _)
      | ok_step (hBE _ (by omega) _ _) | ok_step (hME _ (by omega) _ _)
      | ok_step (call_with_mono hpred _ _ _ _) | ok_step (apply_with_mono hpred _ _)
      | ok_step (construct_with_mono hpred _ _ _ _)
      | ok_step (harr _ (by omega) _) | ok_step (hidx _ (by omega) _) | ok_step (hent _ (by omega) _)
      | ok_step (hpred (by omega) _ _)
      | exact hcs _ (by omega) (OkLe.stuck _) _ _
      | exact hcs _ (by omega) (OkLe.refl _) _ _
      | ok_step (hcs _ (by omega) (OkLe.refl _) _ _)
      | split)

theorem eval_with_mono_k {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, OkLe (eval_with O qa P g n env e) (eval_with O qa' P g n env e)
  | 0, _, hk => fun env e => eval_with_mono_step hm (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_mono_step hm (fun _ =>
    eval_with_mono_k hm k (n - 1) (by omega)) e env

/-- Answers with more `true` keep every value that evaluation finds: a value is found only where
the assumptions hold. -/
theorem eval_with_ok_mono {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P g n env e = .Ok v) : eval_with O qa' P g n env e = .Ok v :=
  eval_with_mono_k hm _ n (Nat.le_refl _) env e v h

theorem call_with_ok_mono {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {v : Value}
    (h : call_with O qa P g n f tps tenv vs = .Ok v) : call_with O qa' P g n f tps tenv vs = .Ok v :=
  call_with_mono (fun _ env e => eval_with_mono_k hm _ _ (Nat.le_refl _) env e) f tps tenv vs v h

theorem apply_with_ok_mono {O : Oracle} {qa qa' : Question → Bool} {P : Program} {g : Bool}
    (hm : ∀ q, qa q = true → qa' q = true) {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : apply_with O qa P g n f vs = .Ok v) : apply_with O qa' P g n f vs = .Ok v :=
  apply_with_mono (fun _ env e => eval_with_mono_k hm _ _ (Nat.le_refl _) env e) f vs v h

end

/-! ## Evaluation with the oracle's answers is evaluation -/

section
variable {O : Oracle} {P : Program} {g : Bool} {n : Int}

/-- Calling a function reads the oracle at the fuels below that of the call. -/
theorem call_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs := by
  rw [call_with, call]
  split
  · rfl
  · next hn => simp only [hpred (by omega)]

theorem apply_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (f : Value) (vs : List Value) : apply_with O O.answer P g n f vs = apply O P g n f vs := by
  rw [apply_with.eq_def, apply.eq_def]
  split
  · split
    · rfl
    · next hn => simp only [hpred (by omega)]
  · rfl

theorem construct_with_answer (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (env : Env) (c : Id) (tps : List Ty) (vs : List Value) :
    construct_with O O.answer P g n env c tps vs = construct O P g n env c tps vs := by
  rw [construct_with, construct]
  simp only [call_with_answer hpred]


theorem eval_list_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_list_with O O.answer P g n env es = eval_list O P g n env es
  | [], _, env => by rw [eval_list_with, eval_list]
  | e :: es, H, env => by
    rw [eval_list_with, eval_list, H e (by simp) env,
      eval_list_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bool_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bool_with O O.answer P g n env e = eval_bool O P g n env e := by rw [eval_bool_with, eval_bool, H]

theorem eval_int_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_int_with O O.answer P g n env e = eval_int O P g n env e := by rw [eval_int_with, eval_int, H]

theorem eval_rm_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_rm_with O O.answer P g n env e = eval_rm O P g n env e := by rw [eval_rm_with, eval_rm, H]

theorem eval_string_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_string_with O O.answer P g n env e = eval_string O P g n env e := by rw [eval_string_with, eval_string, H]

theorem eval_set_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_set_with O O.answer P g n env e = eval_set O P g n env e := by rw [eval_set_with, eval_set, H]

theorem eval_bag_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_bag_with O O.answer P g n env e = eval_bag O P g n env e := by rw [eval_bag_with, eval_bag, H]

theorem eval_and_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_and_with O O.answer P g n env es = eval_and O P g n env es
  | [], _, env => by rw [eval_and_with, eval_and]
  | e :: es, H, env => by
    rw [eval_and_with, eval_and, eval_bool_with_answer (H e (by simp)) env,
      eval_and_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_or_with_answer : ∀ (es : List Expr), (∀ e ∈ es, ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_or_with O O.answer P g n env es = eval_or O P g n env es
  | [], _, env => by rw [eval_or_with, eval_or]
  | e :: es, H, env => by
    rw [eval_or_with, eval_or, eval_bool_with_answer (H e (by simp)) env,
      eval_or_with_answer es (fun a ha => H a (List.mem_cons_of_mem _ ha)) env]

theorem eval_bag_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_bag_entries_with, eval_bag_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_bag_entries_with, eval_bag_entries, hk.1, eval_int_with_answer hk.2]
    simp only [eval_bag_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]

theorem eval_map_entries_with_answer : ∀ (es : List ExprPair),
    (∀ k c, ExprPair.ExprPair k c ∈ es → (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
      (∀ env, eval_with O O.answer P g n env c = eval O P g n env c)) →
    ∀ env acc, eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es
  | [], _, env, acc => by rw [eval_map_entries_with, eval_map_entries]
  | .ExprPair k c :: es, H, env, acc => by
    have hk := H k c (by simp)
    rw [eval_map_entries_with, eval_map_entries, hk.1, hk.2]
    simp only [eval_map_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab))]


theorem eval_array_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_array_with O O.answer P g n env e = eval_array O P g n env e := by rw [eval_array_with, eval_array, H]

theorem eval_index_with_answer {e : Expr} (H : ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) (env : Env) :
    eval_index_with O O.answer P g n env e = eval_index O P g n env e := by rw [eval_index_with, eval_index, H]

theorem eval_entries_with_answer : ∀ (es : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e) →
    ∀ env, eval_entries_with O O.answer P g n env es = eval_entries O P g n env es
  | [], _, env => by rw [eval_entries_with, eval_entries]
  | .ArrayEntry i e :: es, H, env => by
    rw [eval_entries_with, eval_entries, H i e (by simp) env,
      eval_entries_with_answer es (fun a b hab => H a b (List.mem_cons_of_mem _ hab)) env]

set_option maxHeartbeats 1000000 in
/-- Pattern matching with the oracle's answers is pattern matching, for the patterns whose
expressions are smaller than `s`. -/
theorem patterns_with_answer_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      match_pattern_with O O.answer P g n env v p = match_pattern O P g n env v p) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      match_any_with O O.answer P g n env v ps = match_any O P g n env v ps) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      match_patterns_with O O.answer P g n env vs ps = match_patterns O P g n env vs ps)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_with_answer_k s ih hpred k
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_bool_with O O.answer P g n env e = eval_bool O P g n env e :=
      fun e he => eval_bool_with_answer (ih e he)
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O O.answer P g n env es = eval_list O P g n env es := fun es hes =>
      eval_list_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern_with.eq_def, match_pattern.eq_def] <;>
        simp (disch := omega) only [hp, ha, hps, ih, hb, hL, call_with_answer hpred]
    · cases ps with
      | nil => rw [match_any_with, match_any]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any, hp p (by omega) (by omega) env v,
          ha rest (by omega) (by omega) env v]
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns.eq_def]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns.eq_def]
        simp (disch := omega) only [hp, hps]

theorem pattern_with_answer (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    match_pattern_with O O.answer P g n env v p = match_pattern O P g n env v p :=
  (patterns_with_answer_k s ih hpred (sizeOf p + 1)).1 p (by omega) hs env v

theorem cases_with_answer (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e)
    (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e)
    (none : Result Value) :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      eval_cases_with O O.answer P g n env v cs none = eval_cases O P g n env v cs none
  | [], _, env, v => by rw [eval_cases_with, eval_cases]
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases_with, eval_cases, pattern_with_answer s ih hpred pat (by omega) env v,
      cases_with_answer s ih hpred none rest (by omega) env v]
    cases gd with
    | none => simp (disch := omega) only [ih]
    | some e =>
      simp only [Option.some.sizeOf_spec] at hs
      simp (disch := omega) only [ih, eval_bool_with_answer (ih e (by omega))]

/-- One step of the induction on the fuel: evaluation at fuel `n` agrees where the oracles agree
up to `n` and evaluation agrees below `n`. -/
theorem eval_with_answer_step (hpred : 0 < n → ∀ env e, eval_with O O.answer P g (n - 1) env e = eval O P g (n - 1) env e) :
    ∀ e env, eval_with O O.answer P g n env e = eval O P g n env e := by
  suffices H : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e from
    fun e => H _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    have hL : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_list_with O O.answer P g n env es = eval_list O P g n env es := fun es hes =>
      eval_list_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hA : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_and_with O O.answer P g n env es = eval_and O P g n env es := fun es hes =>
      eval_and_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hO : ∀ es : List Expr, sizeOf es < s → ∀ env,
        eval_or_with O O.answer P g n env es = eval_or O P g n env es := fun es hes =>
      eval_or_with_answer es fun e he => ih e (by have := List.sizeOf_lt_of_mem he; omega)
    have hpair : ∀ es : List ExprPair, sizeOf es < s → ∀ k c, ExprPair.ExprPair k c ∈ es →
        (∀ env, eval_with O O.answer P g n env k = eval O P g n env k) ∧
          (∀ env, eval_with O O.answer P g n env c = eval O P g n env c) := fun es hes k c hm => by
      have := List.sizeOf_lt_of_mem hm
      simp only [ExprPair.ExprPair.sizeOf_spec] at this
      exact ⟨ih k (by omega), ih c (by omega)⟩
    have hBE : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_bag_entries_with O O.answer P g n env acc es = eval_bag_entries O P g n env acc es := fun es hes =>
      eval_bag_entries_with_answer es (hpair es hes)
    have hME : ∀ es : List ExprPair, sizeOf es < s → ∀ env acc,
        eval_map_entries_with O O.answer P g n env acc es = eval_map_entries O P g n env acc es := fun es hes =>
      eval_map_entries_with_answer es (hpair es hes)
    have hb : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bool_with O O.answer P g n env e = eval_bool O P g n env e :=
      fun e he => eval_bool_with_answer (ih e he)
    have hi : ∀ e : Expr, sizeOf e < s → ∀ env, eval_int_with O O.answer P g n env e = eval_int O P g n env e :=
      fun e he => eval_int_with_answer (ih e he)
    have hr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_rm_with O O.answer P g n env e = eval_rm O P g n env e :=
      fun e he => eval_rm_with_answer (ih e he)
    have hst : ∀ e : Expr, sizeOf e < s → ∀ env,
        eval_string_with O O.answer P g n env e = eval_string O P g n env e :=
      fun e he => eval_string_with_answer (ih e he)
    have hse : ∀ e : Expr, sizeOf e < s → ∀ env, eval_set_with O O.answer P g n env e = eval_set O P g n env e :=
      fun e he => eval_set_with_answer (ih e he)
    have hbg : ∀ e : Expr, sizeOf e < s → ∀ env, eval_bag_with O O.answer P g n env e = eval_bag O P g n env e :=
      fun e he => eval_bag_with_answer (ih e he)
    have he : ∀ e : Expr, sizeOf e < s → ∀ env, eval_with O O.answer P g n env e = eval O P g n env e := ih
    have harr : ∀ e : Expr, sizeOf e < s → ∀ env, eval_array_with O O.answer P g n env e = eval_array O P g n env e :=
      fun e he => eval_array_with_answer (ih e he)
    have hidx : ∀ e : Expr, sizeOf e < s → ∀ env, eval_index_with O O.answer P g n env e = eval_index O P g n env e :=
      fun e he => eval_index_with_answer (ih e he)
    have hent : ∀ es : List ArrayEntry, sizeOf es < s → ∀ env,
        eval_entries_with O O.answer P g n env es = eval_entries O P g n env es := fun es hes =>
      eval_entries_with_answer es fun i e hm => ih e (by
        have := List.sizeOf_lt_of_mem hm; simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
    have hcs : ∀ cs : List MatchCase, sizeOf cs < s → ∀ none env v,
        eval_cases_with O O.answer P g n env v cs none = eval_cases O P g n env v cs none :=
      fun cs hcs none env v => cases_with_answer s ih hpred none cs hcs env v
    cases e <;> simp at hs <;> rw [eval_with, eval] <;>
      simp (disch := omega) only [he, hL, hA, hO, hBE, hME, hb, hi, hr, hst, hse, hbg, harr, hidx, hent, hcs,
        Oracle.answer,
        call_with_answer hpred, apply_with_answer hpred, construct_with_answer hpred]
    all_goals try rfl
    -- an uninterpreted call evaluates the body of its interpretation below the fuel
    all_goals (split <;> first | rfl | (split; rfl; simp only [hpred (by omega)]))

end

theorem eval_with_answer_k {O : Oracle} {P : Program} {g : Bool} : ∀ (k : Nat) (n : Int), n.toNat ≤ k →
    ∀ env e, eval_with O O.answer P g n env e = eval O P g n env e
  | 0, _, hk => fun env e => eval_with_answer_step (fun hn => absurd hk (by omega)) e env
  | k + 1, n, hk => fun env e => eval_with_answer_step (fun _ =>
    eval_with_answer_k k (n - 1) (by omega)) e env

/-- Evaluation with the oracle's answers is evaluation. -/
@[simp] theorem eval_with_answer {O : Oracle} (P : Program) (g : Bool) (n : Int) (env : Env) (e : Expr) :
    eval_with O O.answer P g n env e = eval O P g n env e :=
  eval_with_answer_k _ n (Nat.le_refl _) env e

theorem eval_with_answer_eq {O : Oracle} : eval_with O O.answer = eval O := by
  funext; simp

@[simp] theorem call_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) (vs : List Value) :
    call_with O O.answer P g n f tps tenv vs = call O P g n f tps tenv vs :=
  call_with_answer (fun _ => eval_with_answer P g _) f tps tenv vs

theorem call_with_answer_eq {O : Oracle} : call_with O O.answer = call O := by
  funext; simp

@[simp] theorem apply_with_answer' {O : Oracle} (P : Program) (g : Bool) (n : Int) (f : Value) (vs : List Value) :
    apply_with O O.answer P g n f vs = apply O P g n f vs :=
  apply_with_answer (fun _ => eval_with_answer P g _) f vs

theorem apply_with_answer_eq {O : Oracle} : apply_with O O.answer = apply O := by
  funext; simp


end Stainless.Semantics
