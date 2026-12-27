/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic

/-!
# The functions of a program

A program's functions are total, and their typing proves it: SystemFR's rule for recursive
functions (`callReduces_fix`). A function's calls return values of the result type on all
arguments of a domain when its body does, assuming that the calls on arguments of a smaller
measure do. The measure is any function of the arguments to the natural numbers, so the rule
is an induction on it, and a call inside the body is typed by the assumption (`reduces_call`).

The rule is stated of a family of functions, which may call each other. A recursive call may
instantiate the type parameters otherwise, and its type environment is the one of the body, so
the domains and the measure are stated of the type arguments and the type environment with the
values. A result type is interpreted in the body's environment, where the parameters are bound
to the arguments.
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- The program defines `f` with these type parameters, parameters and body. -/
def Defines (P : Program) (f : Id) (tparams params : List Id) (body : Expr) : Prop :=
  match P with
  | .Program fs _ _ _ _ _ => ∃ g ptys res, lookup_fun fs f = .Ok (.FunDef g tparams params ptys res body)

/-- The call of `f` returns a value of type `T`, in the environment of the body. -/
def CallReduces (O : Oracle) (P : Program) (f : Id) (tparams params : List Id) (T : Ty)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Prop :=
  ∃ bs r, bind_all params vs = .Ok bs ∧ (∃ fuel, call O.lowA P true fuel f tps tenv vs = .Ok r) ∧
    HasType O P (.Env (bind_types tparams tps tenv) bs) r T

section
variable {O : Oracle} {P : Program}

/-- A call returns what the body does. -/
theorem call_of_body (hO : O.Sound) {f : Id} {tparams params : List Id} {body : Expr}
    (hdef : Defines P f tparams params body) {tps : List Ty} {tenv : List TypeBinding}
    {vs : List Value} {bs : List Binding} {r : Value} (hbs : bind_all params vs = .Ok bs)
    (h : Evals O P (.Env (bind_types tparams tps tenv) bs) body r) :
    ∃ fuel, call O.lowA P true fuel f tps tenv vs = .Ok r := by
  obtain ⟨n, hn⟩ := h
  refine ⟨max n 0 + 1, ?_⟩
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨g, ptys, res, hg⟩ := hdef
  rw [call, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hg, hbs]
  simpa using eval_mono hO (by omega) hn

/-- SystemFR's rule for recursive functions, for the functions `F` of a program, which may call
each other. Their calls return values of their result types on all arguments of their domains
`D` when their bodies do, assuming that the calls on the arguments of the domains of a smaller
measure do. -/
theorem callReduces_fix (hO : O.Sound)
    (F : Id → List Id → List Id → Expr → Ty → Prop)
    (hdef : ∀ f tparams params body T, F f tparams params body T →
      Defines P f tparams params body)
    (D : Id → List Ty → List TypeBinding → List Value → Prop)
    (m : Id → List Ty → List TypeBinding → List Value → Nat)
    (hbind : ∀ f tparams params body T, F f tparams params body T →
      ∀ tps tenv vs, D f tps tenv vs → ∃ bs, bind_all params vs = .Ok bs)
    (hbody : ∀ f tparams params body T, F f tparams params body T →
      ∀ tps tenv vs bs, D f tps tenv vs → bind_all params vs = .Ok bs →
      (∀ g tparams' params' body' T', F g tparams' params' body' T' →
        ∀ tps' tenv' ws, D g tps' tenv' ws → m g tps' tenv' ws < m f tps tenv vs →
        CallReduces O P g tparams' params' T' tps' tenv' ws) →
      Reduces O P (.Env (bind_types tparams tps tenv) bs) body T)
    {f : Id} {tparams params : List Id} {body : Expr} {T : Ty}
    (hF : F f tparams params body T) :
    ∀ tps tenv vs, D f tps tenv vs → CallReduces O P f tparams params T tps tenv vs := by
  intro tps tenv vs
  generalize hk : m f tps tenv vs = k
  induction k using Nat.strongRecOn generalizing f tparams params body T tps tenv vs with
  | _ k ih =>
    intro hD
    obtain ⟨bs, hbs⟩ := hbind _ _ _ _ _ hF tps tenv vs hD
    obtain ⟨r, hr, ht⟩ := hbody _ _ _ _ _ hF tps tenv vs bs hD hbs
      fun g _ _ _ _ hG tps' tenv' ws hD' hlt => ih _ (hk ▸ hlt) hG tps' tenv' ws rfl hD'
    exact ⟨bs, r, hbs, call_of_body hO (hdef _ _ _ _ _ hF) hbs hr, ht⟩

/-- A call whose arguments evaluate returns a value of the result type, in the environment of the
callee's body, when the function's calls do on these arguments. -/
theorem reduces_call (hO : O.Sound) {env : Env} {f : Id} {tparams params : List Id} {T : Ty}
    {tps : List Ty} {args : List Expr} {vs : List Value} (hargs : EvalsList O P env args vs)
    (h : CallReduces O P f tparams params T tps (env_types env) vs) :
    ∃ bs r, bind_all params vs = .Ok bs ∧ Evals O P env (.FunctionInvocation f tps args) r ∧
      HasType O P (.Env (bind_types tparams tps (env_types env)) bs) r T := by
  obtain ⟨bs, r, hbs, ⟨k, hk⟩, ht⟩ := h
  obtain ⟨n, hn⟩ := hargs
  refine ⟨bs, r, hbs, ⟨max n k, ?_⟩, ht⟩
  rw [eval, eval_list_mono hO (by omega) hn]
  exact (call_mono_all hO.toSoundRest.lowA (by omega) f tps (env_types env) vs).ok hk

end

end Stainless.Typing
