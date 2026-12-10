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
    (hR : ∀ f tparams A B, R f = some (tparams, A, B) → ∃ x body,
      Defines P f tparams [x] body ∧ NotFree x A ∧ NotFree x B ∧
      Typed O P (R.union S) (Decreases R m f) (Root x) [(x, A)] body B) :
    SigSound O P (R.union S) := by
  have key : ∀ n f tparams A B v, m f v = n → R f = some (tparams, A, B) → ∀ tps tenv,
      HasType O P (.Env (bind_types tparams tps tenv) []) v A →
      ∃ r, (∃ fuel, call O P fuel f tps tenv [v] = .Ok r) ∧
        HasType O P (.Env (bind_types tparams tps tenv) []) r B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f tparams A B v hm hf tps tenv hv
      obtain ⟨x, body, hdef, hxA, hxB, hb⟩ := hR f tparams A B hf
      have hS' : SigSoundIn O P (R.union S) (fun env => lastArg env = some v)
          (Decreases R m f) := by
        intro g tparams' A' B' hg
        cases hRg : R g with
        | some p =>
          have hp : p = (tparams', A', B') := by simpa [Sig.union, hRg] using hg
          subst hp
          intro env tps' w hI hC hw
          exact ih _ (hm ▸ hC (by simp [hRg]) v hI) g tparams' A' B' w rfl hRg tps' _ hw
        | none =>
          exact hS.in g tparams' A' B' (by simpa [Sig.union, hRg] using hg)
      exact call_of_reduces hO hV hdef hxB tps tenv
        (hb.soundIn hO hV hT hS' (prepends_lastArg v) _
          ⟨.Env _ [], v, rfl, trivial, hasType_bind hO hV hxA hv⟩
          ⟨⟨_, v, rfl⟩, by simp [lastArg, env_vars]⟩)
  intro g tparams A B hg
  cases hRg : R g with
  | some p =>
    have hp : p = (tparams, A, B) := by simpa [Sig.union, hRg] using hg
    subst hp
    exact fun tps tenv v hv => key _ g tparams A B v rfl hRg tps tenv hv
  | none => exact hS g tparams A B (by simpa [Sig.union, hRg] using hg)

/-- A recursive function is total and typed: `f (x : Boolean) = if x then f(false) else 0`, by
the measure that is 1 on `true` and 0 on `false`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x : Id}
    (hdef : Defines P f [] [x] (.IfExpr (.Variable x)
      (.FunctionInvocation f [] [.BooleanLiteral false]) (.IntegerLiteral 0))) :
    SigSound O P ((Sig.empty.extend f [] .BooleanType .IntegerType).union Sig.empty) := by
  let m : Id → Value → Nat := fun _ v => match v with
    | .BoolV true => 1
    | _ => 0
  refine sigSound_rec hO hV hT sigSound_empty m fun g tparams A B hg => ?_
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨x, _, hdef, (Ground.prim .bool).notFree x, (Ground.prim .int).notFree x,
      .ite (.var .head) (.callPrim (by simp [Sig.union, Sig.extend]) .bool .int .bool ?_) .int⟩
    rintro env - ⟨⟨tys, w, rfl⟩, hx⟩ v hv - w' hw'
    have hw : w = .BoolV true := by
      simpa [lookup_var] using lookup_of_evals_var hx
    have hv' : v = .BoolV false := Evals.unique hO hv ⟨0, by rw [eval]⟩
    simp only [lastArg, env_vars, List.getLast?_singleton, Option.some.injEq] at hw'
    subst hw hv' hw'
    simp [m]
  · simp [Sig.extend, hgf, Sig.empty] at hg

end

end Stainless.Typing
