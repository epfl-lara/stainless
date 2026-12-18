/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Resolve
import Stainless.Instance.Values
import Stainless.Canon

/-!
# The same up to type instantiation: scopes of free variables

Whether two expressions are the same up to type instantiation depends only on the variables in
scope that are free in both (`er_restrict`): a scope that keeps those relates them too. So the
terms of a proposition are related in what both capture of their environments.
-/

namespace Stainless.Instance
open Stainless.Semantics

/-- A scope keeps the variables of `S` that `o₁` and `o₂` both select. -/
def Keeps (S S' : Scope) (o₁ o₂ : Id → Bool) : Prop :=
  ∀ x, S x → o₁ x = true → o₂ x = true → S' x

theorem mem_id_false {x : Id} {s : List Id} : mem_id x s = false ↔ x ∉ s := by
  rw [← Stainless.Canon.mem_id_iff]; simp

macro "of_simp" : tactic => `(tactic| simp_all [occurs_free, occurs_free_type,
  occurs_free_types, occurs_free_params, occurs_free_exprs, occurs_free_entries,
  occurs_free_array_entries, occurs_free_cases, occurs_free_guard, occurs_free_pattern,
  occurs_free_patterns, Stainless.Canon.mem_id_iff, mem_id_false])

macro "keeps_tac" : tactic => `(tactic| (
  intro x hx ha hb
  try simp only [Scope.bind, Scope.binds] at hx ⊢
  first
  | exact ‹Keeps _ _ _ _› x hx (by of_simp) (by of_simp)
  | exact (Classical.em _).elim Or.inl (fun hm => Or.inr (by
      rcases hx with hx | hx
      · exact absurd hx hm
      · exact ‹Keeps _ _ _ _› x hx (by of_simp) (by of_simp)))))

macro "restrict_case" : tactic => `(tactic| (
  intros
  rename_i S' hS
  try (have := PRs.ids ‹PRs _ _ _ _ _›)
  first
  | (apply TR.free <;> assumption)
  | (apply TR.param <;> assumption)
  | (apply TR.unfoldL <;> assumption)
  | (apply TR.unfoldR <;> assumption)
  | (constructor <;> first
      | assumption
      | exact hS _ ‹_› (by of_simp) (by of_simp)
      | (apply_assumption <;> keeps_tac))))

/-- Relating two expressions needs only the variables in scope that are free in both. -/
theorem er_restrict {S tys₁ e tys₂ f} (h : ER S tys₁ e tys₂ f) (S' : Scope)
    (hS : Keeps S S' (occurs_free · e) (occurs_free · f)) : ER S' tys₁ e tys₂ f := by
  revert S' hS
  apply ER.rec
    (motive_1 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_type · e)
      (occurs_free_type · f) → TR S' tys₁ e tys₂ f)
    (motive_2 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_types · e)
      (occurs_free_types · f) → TRs S' tys₁ e tys₂ f)
    (motive_3 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_params · e)
      (occurs_free_params · f) → PRs S' tys₁ e tys₂ f)
    (motive_4 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free · e)
      (occurs_free · f) → ER S' tys₁ e tys₂ f)
    (motive_5 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_exprs · e)
      (occurs_free_exprs · f) → ERs S' tys₁ e tys₂ f)
    (motive_6 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_guard · e)
      (occurs_free_guard · f) → OE S' tys₁ e tys₂ f)
    (motive_7 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_entries · e)
      (occurs_free_entries · f) → EPs S' tys₁ e tys₂ f)
    (motive_8 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_array_entries · e)
      (occurs_free_array_entries · f) → AEs S' tys₁ e tys₂ f)
    (motive_9 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_cases · e)
      (occurs_free_cases · f) → MCs S' tys₁ e tys₂ f)
    (motive_10 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_pattern · e)
      (occurs_free_pattern · f) → PT S' tys₁ e tys₂ f)
    (motive_11 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_patterns · e)
      (occurs_free_patterns · f) → PTs S' tys₁ e tys₂ f)
  all_goals first | exact h | restrict_case


/-- Relating two parameter lists needs only the variables in scope that are free in both. -/
theorem prs_restrict {S tys₁ e tys₂ f} (h : PRs S tys₁ e tys₂ f) (S' : Scope)
    (hS : Keeps S S' (occurs_free_params · e) (occurs_free_params · f)) : PRs S' tys₁ e tys₂ f := by
  revert S' hS
  apply PRs.rec
    (motive_1 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_type · e)
      (occurs_free_type · f) → TR S' tys₁ e tys₂ f)
    (motive_2 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_types · e)
      (occurs_free_types · f) → TRs S' tys₁ e tys₂ f)
    (motive_3 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_params · e)
      (occurs_free_params · f) → PRs S' tys₁ e tys₂ f)
    (motive_4 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free · e)
      (occurs_free · f) → ER S' tys₁ e tys₂ f)
    (motive_5 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_exprs · e)
      (occurs_free_exprs · f) → ERs S' tys₁ e tys₂ f)
    (motive_6 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_guard · e)
      (occurs_free_guard · f) → OE S' tys₁ e tys₂ f)
    (motive_7 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_entries · e)
      (occurs_free_entries · f) → EPs S' tys₁ e tys₂ f)
    (motive_8 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_array_entries · e)
      (occurs_free_array_entries · f) → AEs S' tys₁ e tys₂ f)
    (motive_9 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_cases · e)
      (occurs_free_cases · f) → MCs S' tys₁ e tys₂ f)
    (motive_10 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_pattern · e)
      (occurs_free_pattern · f) → PT S' tys₁ e tys₂ f)
    (motive_11 := fun S tys₁ e tys₂ f _ => ∀ S', Keeps S S' (occurs_free_patterns · e)
      (occurs_free_patterns · f) → PTs S' tys₁ e tys₂ f)
  all_goals first | exact h | restrict_case

/-- The variables of `S` free in both `e` and `f`. -/
def Scope.restrict (S : Scope) (e f : Expr) : Scope := fun x => S x ∧ occurs_free x e = true ∧ occurs_free x f = true

theorem Scope.keeps_restrict (S : Scope) (e f : Expr) :
    Keeps S (S.restrict e f) (occurs_free · e) (occurs_free · f) := fun _ hx ha hb => ⟨hx, ha, hb⟩

/-- Environments that agree with related ones on `e` and `f` are related where both are free. -/
theorem VRT.agree {S : Scope} {w₁ w₂ v₁ v₂ : List Binding} {e f : Expr} (hw : VRT S w₁ w₂)
    (h₁ : Local.Agree e v₁ w₁) (h₂ : Local.Agree f v₂ w₂) : VRT (S.restrict e f) v₁ v₂ :=
  fun x ⟨hx, ha, hb⟩ => by rw [h₁ x ha, h₂ x hb]; exact hw x hx

theorem CRT.vrt {S : Scope} {v₁ v₂ : List Binding} {e f : Expr} (h : CRT S e f v₁ v₂) :
    VRT (S.restrict e f) v₁ v₂ :=
  let ⟨_, _, hw, h₁, h₂⟩ := h; hw.agree h₁ h₂

/-- What two terms capture of related environments is related where both are free. -/
theorem VRT.restrict_capture {S : Scope} {v₁ v₂ : List Binding} (hw : VRT S v₁ v₂) (e f : Expr)
    (tys₁ tys₂ : List TypeBinding) :
    VRT (S.restrict e f) (env_vars (Semantics.capture (.Env tys₁ v₁) e)) (env_vars (Semantics.capture (.Env tys₂ v₂) f)) :=
  hw.agree (Local.agree_capture e tys₁ v₁) (Local.agree_capture f tys₂ v₂)

end Stainless.Instance
