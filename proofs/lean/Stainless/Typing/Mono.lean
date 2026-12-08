/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Fuel monotonicity of Stainless's evaluator

With more fuel, `eval` (`Stainless/Semantics.lean`, generated from `proofs/semantics.md`) gives
the same result unless it ran out of fuel (`eval_mono_all`), in every program, for a sound
oracle. This follows Inox's proof (`inox/proofs/lean/Inox/MonoAll.lean`), with the cases of
Stainless's own expressions: pattern matching, arrays and `choose`, and the typing of arrays
with fuel, which a Boolean quantifier uses.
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

theorem le_and_then {a a' b b' : Result Bool} (ha : Le a a') (hb : Le b b') :
    Le (and_then a b) (and_then a' b') := by
  cases ha with
  | inl h => subst h; exact Or.inl rfl
  | inr h =>
    rw [h]
    cases a with
    | Ok x => cases x <;> simp only [and_then] <;> first | exact hb | exact Le.refl _
    | _ => exact Le.refl _

theorem lookup_type_sizes : ∀ {tenv : List TypeBinding} {x y : Id} {u : Ty}
    {uenv : List TypeBinding}, lookup_type tenv x = some (.TypeBinding y u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding z w wenv :: rest, x, y, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · cases h
      simp +arith
    · have := lookup_type_sizes h
      simp +arith only [List.cons.sizeOf_spec] at *
      omega

section TypedAt
variable (hO : O.Sound)
include hO

/-- The types of values whose typing with fuel is monotone in the fuel. -/
abbrev TMono (O : Oracle) (P : Program) (n m : Int) (w : Value) : Prop :=
  ∀ env t, Le (O.typed_at P n env w t) (O.typed_at P m env w t)

theorem le_have_types_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ts, Le (O.have_types_at P n env vs ts) (O.have_types_at P m env vs ts)
  | [], _, env, ts => by rw [hO.have_types_at, hO.have_types_at]; exact Le.refl _
  | w :: ws, h, env, ts => by
    rw [hO.have_types_at, hO.have_types_at]
    cases ts with
    | nil => exact Le.refl _
    | cons t ts =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_have_types_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) env ts)

theorem le_params_typed_at_of : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ps, Le (O.params_typed_at P n env vs ps) (O.params_typed_at P m env vs ps)
  | [], _, env, ps => by
    rw [hO.params_typed_at, hO.params_typed_at]; cases ps <;> exact Le.refl _
  | w :: ws, h, env, ps => by
    rw [hO.params_typed_at, hO.params_typed_at]
    cases ps with
    | nil => exact Le.refl _
    | cons p ps =>
      cases p with
      | Param x t =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_params_typed_at_of (fun w hw => h w (List.mem_cons_of_mem _ hw)) _ ps)

theorem le_sigma_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env ps to, Le (O.sigma_typed_at P n env vs ps to) (O.sigma_typed_at P m env vs ps to)
  | [], _, env, ps, to => by
    rw [hO.sigma_typed_at, hO.sigma_typed_at]
    cases ps with
    | nil => exact Le.refl _
    | cons p ps => cases p; exact Le.refl _
  | w :: ws, h, env, ps, to => by
    rw [hO.sigma_typed_at, hO.sigma_typed_at]
    cases ps with
    | nil =>
      cases ws with
      | nil => exact h w List.mem_cons_self _ _
      | cons _ _ => exact Le.refl _
    | cons p ps =>
      cases p with
      | Param x t =>
      exact le_and_then (h w List.mem_cons_self _ _)
        (le_sigma_typed_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) _ ps to)

theorem le_all_typed_at : ∀ {vs : List Value}, (∀ w ∈ vs, TMono O P n m w) →
    ∀ env t, Le (O.all_typed_at P n env vs t) (O.all_typed_at P m env vs t)
  | [], _, env, t => by rw [hO.all_typed_at, hO.all_typed_at]; exact Le.refl _
  | w :: ws, h, env, t => by
    rw [hO.all_typed_at, hO.all_typed_at]
    exact le_and_then (h w List.mem_cons_self _ _)
      (le_all_typed_at (fun w hw => h w (List.mem_cons_of_mem _ hw)) env t)

theorem le_bag_typed_at : ∀ {xs : List BagEntry}, (∀ x c, BagEntry.BagEntry x c ∈ xs → TMono O P n m x) →
    ∀ env t, Le (O.bag_typed_at P n env xs t) (O.bag_typed_at P m env xs t)
  | [], _, env, t => by rw [hO.bag_typed_at, hO.bag_typed_at]; exact Le.refl _
  | .BagEntry x c :: es, h, env, t => by
    rw [hO.bag_typed_at, hO.bag_typed_at]
    exact le_and_then (Le.refl _) (le_and_then (h x c List.mem_cons_self _ _)
      (le_bag_typed_at (fun x c hx => h x c (List.mem_cons_of_mem _ hx)) env t))

theorem le_map_typed_at : ∀ {xs : List MapEntry},
    (∀ x y, MapEntry.MapEntry x y ∈ xs → TMono O P n m x ∧ TMono O P n m y) →
    ∀ env t u, Le (O.map_typed_at P n env xs t u) (O.map_typed_at P m env xs t u)
  | [], _, env, t, u => by rw [hO.map_typed_at, hO.map_typed_at]; exact Le.refl _
  | .MapEntry x y :: es, h, env, t, u => by
    rw [hO.map_typed_at, hO.map_typed_at]
    exact le_and_then ((h x y List.mem_cons_self).1 _ _)
      (le_and_then ((h x y List.mem_cons_self).2 _ _)
        (le_map_typed_at (fun x y hx => h x y (List.mem_cons_of_mem _ hx)) env t u))

/-- Typing with fuel is monotone in the fuel, where evaluation and calls are. -/
theorem le_typed_at_k
    (he : ∀ e env, Le (eval O P n env e) (eval O P m env e))
    (hc : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs)) :
    ∀ (s : Nat) (v : Value), sizeOf v < s → ∀ (k : Nat) (env : Env) (t : Ty),
      sizeOf (env_types env) + sizeOf t < k →
        Le (O.typed_at P n env v t) (O.typed_at P m env v t) := by
  intro s
  induction s with
  | zero => intro v hv; omega
  | succ s ihs =>
  intro v hv k
  have hT : ∀ w, sizeOf w < s → TMono O P n m w :=
    fun w hw env t => ihs w hw _ env t (Nat.lt_succ_self _)
  have hlist : ∀ (ws : List Value), sizeOf ws < s → ∀ w ∈ ws, TMono O P n m w :=
    fun ws hws w hw => hT w (by have := List.sizeOf_lt_of_mem hw; omega)
  induction k with
  | zero => intro env t hk; omega
  | succ k ihk =>
  intro env t hk
  rw [hO.typed_at, hO.typed_at]
  cases t with
  | TypeParameter x =>
    simp only
    split
    · next y u uenv hl =>
      have := lookup_type_sizes hl
      exact ihk (.Env uenv []) u (by simp only [env_types]; simp at hk; omega)
    · exact Le.refl _
  | TupleType ts =>
    simp only
    split
    · exact le_have_types_at hO (hlist _ (by simp at hv; omega)) _ _
    · exact Le.refl _
  | SetType u =>
    simp only
    split
    · exact le_and_then (le_all_typed_at hO (hlist _ (by simp at hv; omega)) _ _) (Le.refl _)
    · exact Le.refl _
  | BagType u =>
    simp only
    split
    · next xs =>
      refine le_and_then (le_bag_typed_at hO (fun x c hx => hT x ?_) _ _) (Le.refl _)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this hv
      omega
    · exact Le.refl _
  | MapType u w =>
    simp only
    split
    · next xs d =>
      simp only [Value.MapV.sizeOf_spec] at hv
      refine le_and_then (hT d (by omega) _ _)
        (le_and_then (le_map_typed_at hO (fun x y hx => ?_) _ _ _) (Le.refl _))
      have := List.sizeOf_lt_of_mem hx
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨hT x (by omega), hT y (by omega)⟩
    · exact Le.refl _
  | SigmaType ps to =>
    simp only
    split
    · exact le_sigma_typed_at hO (hlist _ (by simp at hv; omega)) _ _ _
    · exact Le.refl _
  | ADTType s args =>
    simp only
    split
    · next c tps vs =>
      have hvs := hlist vs (by simp at hv; omega)
      cases P with
      | Program fs cs ss is eq ft =>
      simp only
      split
      · split
        · refine le_and_then (Le.refl _) (le_and_then (le_params_typed_at_of hO hvs _ _) ?_)
          split
          · exact Le.refl _
          · simp only [invariant_at]
            rcases hc _ _ _ _ with h | h
            · rw [h]; exact Or.inl rfl
            · rw [h]; exact Le.refl _
        · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
  | ArrayType u =>
    simp only
    split
    · exact le_and_then (le_all_typed_at hO (hlist _ (by simp at hv; omega)) _ _) (Le.refl _)
    · exact Le.refl _
  | RefinementType x u p =>
    refine le_and_then (ihk env u (by simp at hk; omega)) ?_
    simp only [holds_at]
    rcases he p (env_bind env x v) with h | h
    · rw [h]; exact Or.inl rfl
    · rw [h]; exact Le.refl _
  | _ => exact Le.refl _

theorem le_params_typed_at
    (he : ∀ e env, Le (eval O P n env e) (eval O P m env e))
    (hc : ∀ f tps tenv vs, Le (call O P n f tps tenv vs) (call O P m f tps tenv vs))
    (vs : List Value) (env : Env) (ps : List Param) :
    Le (O.params_typed_at P n env vs ps) (O.params_typed_at P m env vs ps) :=
  le_params_typed_at_of hO (fun w _ env t => le_typed_at_k hO he hc _ w (Nat.lt_succ_self _) _
    env t (Nat.lt_succ_self (sizeOf (env_types env) + sizeOf t))) env ps

end TypedAt

theorem le_typed_instance {n' m' : Int} {env : Env} {ps : List Param} {body : Expr}
    {vs : List Value}
    (hT : Le (O.params_typed_at P n' env vs ps) (O.params_typed_at P m' env vs ps))
    (hI : Le (instance_ O P n env ps vs body) (instance_ O P m env ps vs body))
    (hn : n' = n - 1) (hm : m' = m - 1) :
    Le (typed_instance O P n env ps vs body) (typed_instance O P m env ps vs body) := by
  subst hn hm
  simp only [typed_instance]
  rcases hT with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]
    split
    · exact hI
    · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

open Classical in
theorem le_bool_forall (hO : O.Sound) (hnm : n ≤ m) {env : Env} {ps : List Param} {body : Expr}
    (hi' : 0 < n → ∀ vs,
      Le (typed_instance O P n env ps vs body) (typed_instance O P m env ps vs body)) :
    Le (O.bool_forall_result P n env ps body) (O.bool_forall_result P m env ps body) := by
  rw [hO.bool_forall_result P n, hO.bool_forall_result P m]
  by_cases h0 : n ≤ 0
  · rw [dif_pos h0]; exact Or.inl rfl
  rw [dif_neg h0, dif_neg (show ¬ m ≤ 0 by omega)]
  have hi := hi' (by omega)
  by_cases hA : ∃ vs, typed_instance O P n env ps vs body = .Ok (.BoolV false)
  · have hA' : ∃ vs, typed_instance O P m env ps vs body = .Ok (.BoolV false) :=
      let ⟨vs, h⟩ := hA; ⟨vs, (hi vs).ok h⟩
    rw [dif_pos (show decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA),
      dif_pos (show decide (∃ vs, decide (typed_instance O P m env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA')]
    exact Le.refl _
  by_cases hB : ∃ vs, typed_instance O P n env ps vs body = .OutOfFuel
  · rw [dif_neg (show ¬ decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .Ok (.BoolV false)) = true) = true by simpa using hA),
      dif_pos (show decide (∃ vs, decide (typed_instance O P n env ps vs body =
        .OutOfFuel) = true) = true by simpa using hB)]
    exact Or.inl rfl
  have heq : ∀ vs, typed_instance O P m env ps vs body = typed_instance O P n env ps vs body :=
    fun vs => by
      rcases hi vs with h | h
      · exact absurd ⟨vs, h⟩ hB
      · exact h
  simp only [heq]
  exact Le.refl _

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
  | exact le_bool_forall hO hnm fun hn vs => le_typed_instance (htyped hn _ _ _)
      (le_instance (fun env' => ih _ (by omega) env') vs) rfl rfl
  | rw [construct, construct]
  | (split <;> rename_i hc <;> first
      | (rw [hc]; dsimp only) | (rw [hc]) | (rw [dif_pos hc]) | (rw [dif_neg hc])
      | (rw [if_pos hc]) | (rw [if_neg hc]) | skip)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.Sound) (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P (n - 1) env e) (eval O P (m - 1) env e))
    (htyped : 0 < n → ∀ vs env ps,
      Le (O.params_typed_at P (n - 1) env vs ps) (O.params_typed_at P (m - 1) env vs ps)) :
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
  | 0 => fun _ _ hn hnm => eval_step hO hnm (fun h => absurd h (by omega))
      (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm =>
    eval_step hO hnm (fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega))
      (fun _ => le_params_typed_at hO (eval_mono_all_k hO k _ _ (by omega) (by omega))
        (le_call_of (by omega) fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega)))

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
