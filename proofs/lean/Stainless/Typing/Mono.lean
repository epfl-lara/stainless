/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Fuel monotonicity of Stainless's evaluator

With more fuel, `eval` (`Stainless/Semantics.lean`, generated from `proofs/semantics.md`) gives
the same result unless it ran out of fuel (`eval_mono_all`), in every program, for a sound
oracle. This follows Inox's proof (`inox/proofs/lean/Inox/MonoAll.lean`), with the cases of
Stainless's own expressions: pattern matching, arrays and `choose`.
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- `r'` is `r`, unless `r` is `OutOfFuel`: what a result becomes with more fuel. -/
def Le {α : Type} (r r' : Result α) : Prop := r = .OutOfFuel ∨ r' = r

theorem Le.ok {α : Type} {r r' : Result α} {v : α} (h : Le r r') (e : r = .Ok v) :
    r' = .Ok v := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.stuck {α : Type} {r r' : Result α} (h : Le r r') (e : r = .Stuck) : r' = .Stuck := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.refl {α : Type} (r : Result α) : Le r r := Or.inr rfl

macro "le_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact Or.inl rfl
  | (rw [Le.ok $h heq]; dsimp only)
  | (rw [Le.stuck $h heq]; exact Le.refl _)))


section
variable {O : Oracle} {P : Program} {n m : Int}

theorem le_bool {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_bool O P n env e) (eval_bool O P m env e) := by
  rw [eval_bool, eval_bool]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_set O P n env e) (eval_set O P m env e) := by
  rw [eval_set, eval_set]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P n env a) (eval O P m env a)) :
    Le (eval_list O P n env es) (eval_list O P m env es) := by
  induction es with
  | nil => rw [eval_list, eval_list]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_list, eval_list]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P n env a) (eval O P m env a)) :
    Le (eval_and O P n env es) (eval_and O P m env es) := by
  induction es with
  | nil => rw [eval_and, eval_and]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_and, eval_and]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P n env a) (eval O P m env a)) :
    Le (eval_or O P n env es) (eval_or O P m env es) := by
  induction es with
  | nil => rw [eval_or, eval_or]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_or, eval_or]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem call_zero (h : n ≤ 0) (f tps tenv vs) :
    Le (call O P n f tps tenv vs) (call O P m f tps tenv vs) := by
  rw [call, dite_eq_left_of_eq_true (eq_true h)]; exact Or.inl rfl

theorem le_int {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_int O P n env e) (eval_int O P m env e) := by
  rw [eval_int, eval_int]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_rm O P n env e) (eval_rm O P m env e) := by
  rw [eval_rm, eval_rm]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_string O P n env e) (eval_string O P m env e) := by
  rw [eval_string, eval_string]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_bag O P n env e) (eval_bag O P m env e) := by
  rw [eval_bag, eval_bag]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (eval O P n env a) (eval O P m env a)) →
      Le (eval_list O P n env es) (eval_list O P m env es) :=
  fun h => le_list h

theorem le_bag_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P n env k) (eval O P m env k) ∧ Le (eval O P n env c) (eval O P m env c)) →
      Le (eval_bag_entries O P n env acc es) (eval_bag_entries O P m env acc es)
  | [], acc, _ => by rw [eval_bag_entries, eval_bag_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    split
    · exact le_bag_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    · exact Le.refl _
    · exact Le.refl _

theorem le_map_entries {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P n env k) (eval O P m env k) ∧ Le (eval O P n env c) (eval O P m env c)) →
      Le (eval_map_entries O P n env acc es) (eval_map_entries O P m env acc es)
  | [], acc, _ => by rw [eval_map_entries, eval_map_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_map_entries, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    split
    · exact le_map_entries _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)
    · exact Le.refl _
    · exact Le.refl _

theorem le_instance {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', Le (eval O P n env' body) (eval O P m env' body)) (vs : List Value) :
    Le (instance_ O P n env ps vs body) (instance_ O P m env ps vs body) := by
  cases env
  simp only [instance_]
  split
  · exact h _
  · exact Le.refl _
  · exact Le.refl _

theorem le_forall (hO : O.Sound) {env : Env} {ps : List Param} {body : Expr}
    (h : ∀ env', Le (eval O P n env' body) (eval O P m env' body)) :
    Le (O.forall_result P n env ps body) (O.forall_result P m env ps body) := by
  have hi := le_instance (env := env) (ps := ps) h
  rw [hO.forall_result, hO.forall_result]
  split
  · next hA =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hA
    obtain ⟨vs, h1, h2⟩ := hA
    split
    · exact Le.refl _
    · next hA' =>
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hA'
      exact absurd ⟨vs, h1, (hi vs).ok h2⟩ hA'
  · next hA =>
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hA
    split
    · exact Or.inl rfl
    · next hB =>
      simp only [decide_eq_true_eq, Bool.and_eq_true] at hB
      -- no instance is false or out of fuel with more fuel either
      have hA' : ¬ ∃ vs, O.params_have_types P env vs ps = true ∧
          instance_ O P m env ps vs body = .Ok (.BoolV false) := by
        intro ⟨vs, h1, h2⟩
        rcases hi vs with h3 | h3
        · exact hB ⟨vs, h1, h3⟩
        · exact hA ⟨vs, h1, h3 ▸ h2⟩
      have hB' : ¬ ∃ vs, O.params_have_types P env vs ps = true ∧
          instance_ O P m env ps vs body = .OutOfFuel := by
        intro ⟨vs, h1, h2⟩
        rcases hi vs with h3 | h3
        · exact hB ⟨vs, h1, h3⟩
        · exact hB ⟨vs, h1, h3 ▸ h2⟩
      have hiff : ∀ vs, O.params_have_types P env vs ps = true →
          instance_ O P m env ps vs body = instance_ O P n env ps vs body := by
        intro vs hp
        rcases hi vs with h3 | h3
        · exact absurd ⟨vs, hp, h3⟩ hB
        · exact h3
      split
      · next hC =>
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC
        split
        · next hA'' =>
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hA''
          exact absurd hA'' hA'
        · split
          · next hB'' =>
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hB''
            exact absurd hB'' hB'
          · split
            · exact Le.refl _
            · next hC' =>
              simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC'
              refine absurd (fun vs => ?_) hC'
              rcases hC vs with h1 | h1
              · exact .inl h1
              · cases hp : O.params_have_types P env vs ps
                · exact .inl rfl
                · exact .inr ((hiff vs hp).trans h1)
      · next hC =>
        simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC
        split
        · next hA'' =>
          simp only [decide_eq_true_eq, Bool.and_eq_true] at hA''
          exact absurd hA'' hA'
        · split
          · next hB'' =>
            simp only [decide_eq_true_eq, Bool.and_eq_true] at hB''
            exact absurd hB'' hB'
          · split
            · next hC' =>
              simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hC'
              refine absurd (fun vs => ?_) hC
              rcases hC' vs with h1 | h1
              · exact .inl h1
              · cases hp : O.params_have_types P env vs ps
                · exact .inl rfl
                · exact .inr ((hiff vs hp).symm.trans h1)
            · exact Le.refl _

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (f tps tenv vs) : Le (call O P n f tps tenv vs) (call O P m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq =>
    rw [call, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd _
      obtain ⟨g, tparams, params, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

theorem le_apply_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (f : Value) (vs : List Value) : Le (apply O P n f vs) (apply O P m f vs) := by
  unfold apply
  split
  · by_cases h0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
  · exact Le.refl _

theorem le_array {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_array O P n env e) (eval_array O P m env e) := by
  rw [eval_array, eval_array]; le_step h; exact Le.refl _

theorem le_index {env : Env} {e : Expr} (h : Le (eval O P n env e) (eval O P m env e)) :
    Le (eval_index O P n env e) (eval_index O P m env e) := by
  rw [eval_index, eval_index]; le_step h; exact Le.refl _

theorem le_entries {env : Env} :
    ∀ {es : List ArrayEntry}, (∀ i e, ArrayEntry.ArrayEntry i e ∈ es →
      Le (eval O P n env e) (eval O P m env e)) →
      Le (eval_entries O P n env es) (eval_entries O P m env es)
  | [], _ => by rw [eval_entries, eval_entries]; exact Le.refl _
  | .ArrayEntry i e :: rest, h => by
    rw [eval_entries, eval_entries]
    le_step (h i e List.mem_cons_self)
    le_step (le_entries fun i e hm => h i e (List.mem_cons_of_mem _ hm))
    exact Le.refl _

set_option maxHeartbeats 1000000 in
/-- Monotonicity of pattern matching, for the patterns whose expressions are smaller than `s`. -/
theorem le_patterns_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P n env e) (eval O P m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs)) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      Le (match_pattern O P n env v p) (match_pattern O P m env v p)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      Le (match_any O P n env v ps) (match_any O P m env v ps)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      Le (match_patterns O P n env vs ps) (match_patterns O P m env vs ps))
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := le_patterns_k s ih hcall k
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern.eq_def, match_pattern.eq_def] <;> (try dsimp only) <;>
        repeat' (first
          | exact Le.refl _
          | exact Or.inl rfl
          | le_step (hps _ (by omega) (by omega) _ _)
          | le_step (ha _ (by omega) (by omega) _ _)
          | le_step (hp _ (by omega) (by omega) _ _)
          | le_step (ih _ (by omega) _)
          | le_step (le_bool (ih _ (by omega) _))
          | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
          | le_step (hcall _ _ _ _)
          | (split <;> rename_i hc <;> first
              | (rw [dif_pos hc]) | (rw [dif_neg hc]) | (rw [if_pos hc]) | (rw [if_neg hc]) | skip))
    · cases ps with
      | nil => rw [match_any, match_any]; exact Le.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any, match_any]
        le_step (hp p (by omega) (by omega) env v)
        split
        · exact ha rest (by omega) (by omega) env v
        · exact Le.refl _
    · cases ps with
      | nil => rw [match_patterns.eq_def, match_patterns.eq_def]; exact Le.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns.eq_def, match_patterns.eq_def]; dsimp only
        split
        · exact Le.refl _
        · le_step (hp p (by omega) (by omega) env _)
          split
          · exact Le.refl _
          · le_step (hps rest (by omega) (by omega) env _)
            exact Le.refl _

theorem le_pattern (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P n env e) (eval O P m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs))
    (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    Le (match_pattern O P n env v p) (match_pattern O P m env v p) :=
  (le_patterns_k s ih hcall (sizeOf p + 1)).1 p (by omega) hs env v

theorem le_cases (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P n env e) (eval O P m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs))
    {none none' : Result Value} (hnone : Le none none') :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      Le (eval_cases O P n env v cs none) (eval_cases O P m env v cs none')
  | [], _, env, v => by rw [eval_cases, eval_cases]; exact hnone
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases, eval_cases]
    le_step (le_pattern s ih hcall pat (by omega) env v)
    split
    · exact le_cases s ih hcall hnone rest (by omega) env v
    · split
      cases gd with
      | none => exact ih rhs (by omega) _
      | some g =>
        simp only [Option.some.sizeOf_spec] at hs
        dsimp only
        le_step (le_bool (ih g (by omega) _))
        split
        · exact ih rhs (by omega) _
        · exact le_cases s ih hcall hnone rest (by omega) _ v

set_option hygiene false in
/-- One step of the monotonicity proof of `eval`: the subexpressions are smaller than `s`. -/
macro "mono_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ih _ (by omega) _)
  | le_step (le_bool (ih _ (by omega) _))
  | le_step (le_int (ih _ (by omega) _))
  | le_step (le_set (ih _ (by omega) _))
  | le_step (le_bag (ih _ (by omega) _))
  | le_step (le_rm (ih _ (by omega) _))
  | le_step (le_string (ih _ (by omega) _))
  | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | le_step (le_bag_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_map_entries _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_array (ih _ (by omega) _))
  | le_step (le_index (ih _ (by omega) _))
  | le_step (le_entries fun i e hm => ih e (by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ArrayEntry.ArrayEntry.sizeOf_spec] at h1; omega) _)
  | le_step (le_cases _ ih hcall (Le.refl _) _ (by omega) _ _)
  | exact le_cases _ ih hcall (Le.refl _) _ (by omega) _ _
  | (rw [show Program.Program P.1 P.2 P.3 P.4 P.5 = P from rfl])
  | le_step (hpred (by omega) _ _)
  | le_step (hcall _ _ _ _)
  | le_step (happ _ _)
  | exact ih _ (by omega) _
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_forall hO fun env' => ih _ (by omega) env'
  | rw [construct, construct]
  | (split <;> rename_i hc <;> first
      | (rw [hc]; dsimp only) | (rw [hc]) | (rw [dif_pos hc]) | (rw [dif_neg hc])
      | (rw [if_pos hc]) | (rw [if_neg hc]) | skip)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.Sound) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e)) :
    ∀ e env, Le (eval O P n env e) (eval O P m env e) := by
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P n env e) (eval O P m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e
    case Choose res tps args tpe pred =>
      simp at hs
      rw [eval, eval]
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
      by_cases h0 : n ≤ 0
      · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
      rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ m ≤ 0))]
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      dsimp only
      split
      · rename_i i hi
        obtain ⟨g, us, params, body⟩ := i
        dsimp only
        split
        · le_step (hpred (by omega) _ _)
          le_step (le_bool (ih _ (by omega) _))
          exact Le.refl _
        · exact Le.refl _
        · exact Le.refl _
      · exact Le.refl _
      · exact Le.refl _
    all_goals (try simp at hs) <;> rw [eval, eval] <;> mono_auto

theorem eval_mono_all_k (hO : O.Sound) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ e env,
      Le (eval O P n env e) (eval O P m env e)
  | 0 => fun _ _ hn hnm => eval_step hO hnm fun h => absurd h (by omega)
  | k + 1 => fun _ _ hn hnm =>
    eval_step hO hnm fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega)

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem eval_mono_all (hO : O.Sound) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (eval O P n env e) (eval O P m env e) :=
  eval_mono_all_k hO _ n m (Nat.le_refl _) hnm e env

theorem pred_mono_all (hO : O.Sound) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e) :=
  fun _ => eval_mono_all hO (by omega)

theorem call_mono_all (hO : O.Sound) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P n f tps tenv vs) (call O P m f tps tenv vs) :=
  le_call_of hnm (pred_mono_all hO hnm) f tps tenv vs

theorem apply_mono_all (hO : O.Sound) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (apply O P n f vs) (apply O P m f vs) :=
  le_apply_of hnm (pred_mono_all hO hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem apply_ok_unique (hO : O.Sound) {f : Value} {vs : List Value} {v v' : Value}
    (h : apply O P n f vs = .Ok v) (h' : apply O P m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (apply_mono_all hO hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (apply_mono_all hO hnm f vs).ok h'; rw [h] at this; cases this; rfl

end

end Stainless.Typing
