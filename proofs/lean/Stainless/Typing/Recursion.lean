/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Judgment

/-!
# Recursive functions

A group of functions of one parameter that call each other recursively is total at its
signatures `R` when the judgment types their bodies under `R` (and the signatures `S` of the
functions before them), where each call to a function of the group decreases a measure `m` of
the function and its argument (`sigSound_rec`): SystemFR's typing of recursive functions, with
the termination measure of Stainless's `decreases`. The judgment's path conditions (`Φ`) are
what proves a call's argument smaller: the conditions of the `if`s around it, in the
environment of the body (`Root`), which binds the parameter to the argument of the current call
(`lastArg`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The signatures of `R`, then of `S`. -/
def Sig.union (R S : Sig) : Sig := fun f =>
  match R f with
  | some p => some p
  | none => S f

/-- The value of an environment's first binding: the argument of the call whose body it is
the environment of. -/
def lastArg (env : Env) : Option Value :=
  match (env_vars env).getLast? with
  | some (.Binding _ v) => some v
  | none => none

theorem lastArg_bind {env : Env} {x : Id} {v w : Value} (h : lastArg env = some w) :
    lastArg (env_bind env x v) = some w := by
  obtain ⟨tys, vars⟩ := env
  cases vars with
  | nil => simp [lastArg, env_vars] at h
  | cons b bs => simpa [lastArg, env_bind, env_vars, List.getLast?_cons_cons] using h

theorem prepends_lastArg (w : Value) : Prepends (fun env => lastArg env = some w) :=
  fun _ _ _ h => lastArg_bind h

/-- The calls that the body of `f` makes from `env` decrease the measure on the functions of the
group `R`. -/
def Decreases (R : Sig) (m : Id → Value → Nat) (f : Id) (env : Env) (g : Id) (v : Value) :
    Prop :=
  (R g).isSome → ∀ w, lastArg env = some w → m g v < m f w

section
variable {O : Oracle} {P : Program}

/-- A group of recursive functions is total at its signatures `R`, given those of the functions
`S` before it, when the judgment types each body under them, with calls to the group that
decrease the measure `m`. -/
theorem sigSound_rec (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {R S : Sig}
    (hS : SigSound O P S) (m : Id → Value → Nat)
    (hR : ∀ f A B, R f = some (A, B) → Prim A ∧ Prim B ∧ ∃ x body, Defines P f [] [x] body ∧
      Typed O P (R.union S) (Decreases R m f) (Root x) [(x, A)] body B) :
    SigSound O P (R.union S) := by
  have key : ∀ n f A B v, m f v = n → R f = some (A, B) → HasType O P (.Env [] []) v A →
      ∀ tenv, ∃ r, (∃ fuel, call O P fuel f [] tenv [v] = .Ok r) ∧
        HasType O P (.Env [] []) r B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f A B v hm hf hv tenv
      obtain ⟨hA, hB, x, body, hdef, hb⟩ := hR f A B hf
      have hS' : SigSoundIn O P (R.union S) (fun env => lastArg env = some v)
          (Decreases R m f) := by
        intro g A' B' hg
        cases hRg : R g with
        | some p =>
          have hp : p = (A', B') := by simpa [Sig.union, hRg] using hg
          subst hp
          obtain ⟨hA', hB', -⟩ := hR g A' B' hRg
          refine ⟨hA', hB', fun env w hI hC hw => ?_⟩
          exact ih _ (hm ▸ hC (by simp [hRg]) v hI) g A' B' w rfl hRg hw _
        | none =>
          exact hS.in g A' B' (by simpa [Sig.union, hRg] using hg)
      exact call_of_reduces hO hdef hB tenv
        (hb.soundIn hO hV hT hS' (prepends_lastArg v) _
          ⟨.Env [] [], v, rfl, trivial, hA.hasType_env hv⟩ ⟨⟨v, rfl⟩, by simp [lastArg, env_vars]⟩)
  intro g A B hg
  cases hRg : R g with
  | some p =>
    have hp : p = (A, B) := by simpa [Sig.union, hRg] using hg
    subst hp
    obtain ⟨hA, hB, -⟩ := hR g A B hRg
    exact ⟨hA, hB, fun tenv v hv => key _ g A B v rfl hRg hv tenv⟩
  | none => exact hS g A B (by simpa [Sig.union, hRg] using hg)

/-- A recursive function is total and typed: `f (x : Boolean) = if x then f(false) else 0`, by
the measure that is 1 on `true` and 0 on `false`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x : Id}
    (hdef : Defines P f [] [x] (.IfExpr (.Variable x)
      (.FunctionInvocation f [] [.BooleanLiteral false]) (.IntegerLiteral 0))) :
    SigSound O P ((Sig.empty.extend f .BooleanType .IntegerType).union Sig.empty) := by
  let R := Sig.empty.extend f .BooleanType .IntegerType
  let m : Id → Value → Nat := fun _ v => match v with
    | .BoolV true => 1
    | _ => 0
  refine sigSound_rec hO hV hT sigSound_empty m fun g A B hg => ?_
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    refine ⟨.bool, .int, x, _, hdef, .ite (.var .head)
      (.call (by simp [Sig.union, Sig.extend]) .bool ?_) .int⟩
    rintro env - ⟨⟨w, rfl⟩, hx⟩ v hv - w' hw'
    have hw : w = .BoolV true := by
      simpa [lookup_var] using lookup_of_evals_var hx
    have hv' : v = .BoolV false := Evals.unique hO hv ⟨0, by rw [eval]⟩
    simp only [lastArg, env_vars, List.getLast?_singleton, Option.some.injEq] at hw'
    subst hw hv' hw'
    simp [m]
  · simp [Sig.extend, hgf, Sig.empty] at hg

end

end Stainless.Typing
