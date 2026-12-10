/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Judgment

/-!
# Recursive functions

A group of functions that call each other recursively is total at its signatures `R` when the
judgment types their bodies under `R` (and the signatures `S` of the functions before them),
where each call to a function of the group decreases a measure `m` of the function and its
arguments (`sigSound_rec`): SystemFR's typing of recursive functions, with the termination
measure of Stainless's `decreases`. The judgment's path conditions (`Φ`) are what proves a
call's arguments smaller: the conditions of the `if`s around it, in the environment of the body
(`Root`), whose first bindings are the arguments of the current call (`lastArgs`, `Frame`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The signatures of `R`, then of `S`. -/
def Sig.union (R S : Sig) : Sig := fun f =>
  match R f with
  | some p => some p
  | none => S f

/-- The values of an environment's first `n` bindings: the arguments of the call whose body it is
the environment of, for a function of `n` parameters. -/
def lastArgs (n : Nat) (env : Env) : List Value :=
  ((env_vars env).drop ((env_vars env).length - n)).map Binding.value

theorem lastArgs_bind {n : Nat} {env : Env} {x : Id} {v : Value}
    (h : n ≤ (env_vars env).length) :
    lastArgs n (env_bind env x v) = lastArgs n env := by
  obtain ⟨tys, vars⟩ := env
  simp only [env_vars] at h
  simp only [lastArgs, env_bind, env_vars, List.length_cons]
  rw [Nat.sub_add_comm h, List.drop_succ_cons]

/-- The environments of a body of a function of `n` parameters, called on `vs`. -/
def Frame (n : Nat) (vs : List Value) (env : Env) : Prop :=
  n ≤ (env_vars env).length ∧ lastArgs n env = vs

theorem prepends_frame (n : Nat) (vs : List Value) : Prepends (Frame n vs) :=
  fun env x v ⟨hl, h⟩ => ⟨by obtain ⟨_, _⟩ := env; simp [env_bind, env_vars] at hl ⊢; omega,
    (lastArgs_bind hl).trans h⟩

theorem frame_root {params : List Id} {vs : List Value} {bs : List Binding}
    (h : bind_all params vs = .Ok bs) (tys : List TypeBinding) :
    Frame params.length vs (.Env tys bs) := by
  obtain ⟨hl, hv⟩ := bind_all_values h
  refine ⟨by simp [env_vars, hl], ?_⟩
  simp [lastArgs, env_vars, hl, hv]

/-- The calls that the body of `f`, a function of `n` parameters, makes from `env` decrease the
measure on the functions of the group `R`. -/
def Decreases (R : Sig) (m : Id → List Value → Nat) (f : Id) (n : Nat) (env : Env) (g : Id)
    (vs : List Value) : Prop :=
  (R g).isSome → m g vs < m f (lastArgs n env)

section
variable {O : Oracle} {P : Program}

theorem EvalsList.unique (hO : O.Sound) {env : Env} {es : List Expr} {vs ws : List Value}
    (hv : EvalsList O P env es vs) (hw : EvalsList O P env es ws) : vs = ws := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨k, hk⟩ := hw
  have h1 := eval_list_mono hO (Int.le_max_left n k) hn
  have h2 := eval_list_mono hO (Int.le_max_right n k) hk
  rw [h1] at h2
  exact Result.Ok.inj h2

/-- A group of recursive functions is total at its signatures `R`, given those of the functions
`S` before it, when the judgment types each body under them, with calls to the group that
decrease the measure `m`. -/
theorem sigSound_rec (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {R S : Sig}
    (hS : SigSound O P S) (m : Id → List Value → Nat)
    (hR : ∀ f tparams As B, R f = some (tparams, As, B) → ∃ params body,
      Defines P f tparams params body ∧ params.length = As.length ∧
      (∀ x ∈ params, ∀ A ∈ As, NotFree x A) ∧ (∀ x ∈ params, NotFree x B) ∧
      Typed O P (R.union S) (Decreases R m f params.length) (Root params) (params.zip As)
        body B) :
    SigSound O P (R.union S) := by
  have key : ∀ n f tparams As B vs, m f vs = n → R f = some (tparams, As, B) → ∀ tps tenv,
      ArgsHaveTypes O P (.Env (bind_types tparams tps tenv) []) vs As →
      ∃ r, (∃ fuel, call O P fuel f tps tenv vs = .Ok r) ∧
        HasType O P (.Env (bind_types tparams tps tenv) []) r B := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f tparams As B vs hm hf tps tenv hv
      obtain ⟨params, body, hdef, hl, hxA, hxB, hb⟩ := hR f tparams As B hf
      have hS' : SigSoundIn O P (R.union S) (Frame params.length vs)
          (Decreases R m f params.length) := by
        intro g tparams' As' B' hg
        cases hRg : R g with
        | some p =>
          have hp : p = (tparams', As', B') := by simpa [Sig.union, hRg] using hg
          subst hp
          intro env tps' ws hI hC hw
          have hlt := hC (by simp [hRg])
          rw [hI.2, hm] at hlt
          exact ih _ hlt g tparams' As' B' ws rfl hRg tps' _ hw
        | none =>
          exact hS.in g tparams' As' B' (by simpa [Sig.union, hRg] using hg)
      obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans hv.length_eq.symm)
      exact call_of_reduces hO hV hdef hxB hbs tps tenv
        (hb.soundIn hO hV hT hS' (prepends_frame _ vs) _ (sat_of_bind_all hO hV hbs hxA hv)
          ⟨⟨_, vs, bs, hbs, rfl⟩, frame_root hbs _⟩)
  intro g tparams As B hg
  cases hRg : R g with
  | some p =>
    have hp : p = (tparams, As, B) := by simpa [Sig.union, hRg] using hg
    subst hp
    exact fun tps tenv vs hv => key _ g tparams As B vs rfl hRg tps tenv hv
  | none => exact hS g tparams As B (by simpa [Sig.union, hRg] using hg)

/-- A recursive function is total and typed: `f (x : Boolean) = if x then f(false) else 0`, by
the measure that is 1 on `true` and 0 on `false`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x : Id}
    (hdef : Defines P f [] [x] (.IfExpr (.Variable x)
      (.FunctionInvocation f [] [.BooleanLiteral false]) (.IntegerLiteral 0))) :
    SigSound O P ((Sig.empty.extend f [] [.BooleanType] .IntegerType).union Sig.empty) := by
  let m : Id → List Value → Nat := fun _ vs => match vs with
    | [.BoolV true] => 1
    | _ => 0
  refine sigSound_rec hO hV hT sigSound_empty m fun g tparams As B hg => ?_
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    refine ⟨[x], _, hdef, rfl, by simp [(Ground.prim .bool).notFree x],
      by simp [(Ground.prim .int).notFree x],
      .ite (.var .head) (.callPrim (by simp [Sig.union, Sig.extend]) (by simp; exact .bool) .int
        rfl (Typed.single .bool) ?_) .int⟩
    rintro env - ⟨⟨tys, vs, bs, hbs, rfl⟩, hx⟩ ws hws -
    obtain ⟨v, vs', bs', rfl, rfl, hbs'⟩ := bind_all_cons_inv hbs
    cases vs' <;> simp [bind_all] at hbs'
    subst hbs'
    have hw : v = .BoolV true := by
      simpa [lookup_var] using lookup_of_evals_var hx
    have hws' : ws = [.BoolV false] :=
      EvalsList.unique hO hws (evalsList_cons hO ⟨0, by rw [eval]⟩ evalsList_nil)
    subst hw hws'
    simp [m, lastArgs, env_vars, Binding.value]
  · simp [Sig.extend, hgf, Sig.empty] at hg

end

end Stainless.Typing
