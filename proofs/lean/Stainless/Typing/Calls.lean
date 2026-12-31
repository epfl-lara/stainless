/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrows
import Stainless.Typing.Functions

/-!
# Calls to the functions of a program

The judgment types a call to a function of the program by the function's signature, from a
table of signatures (`Sig`). A signature names the parameters, and its result type may refer to
them (a postcondition). The table is sound (`SigSound`) when every call of a function of the
table on values of its parameter types returns a value of its result type, in the environment of
the body, which binds the type parameters to the call's type arguments and the parameters to the
arguments. That is the totality of the function. `sigSound_extend` in `Typing/Programs.lean`
proves it of a function whose body the judgment types under the signatures of the functions
defined before it, and `sigSound_rec` in `Typing/Recursion.lean` of a group of recursive
functions.

The parameters' types don't refer to the parameters. The call rule (`semTyped_call`) relates
the arguments' types and the call's type to the signature's types in the environment of the
body, and `Typing/Programs.lean` gives its forms for primitive types, polymorphic functions and
postconditions.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The signature of a function: its type parameters, its parameters and their types, the type
of its result, which may refer to the parameters (a postcondition), and its precondition, of the
environment of its body. The precondition holds where the parameters have their dependent types
(of which `types` are the bases) and the function's `require`s hold. -/
structure Signature where
  tparams : List Id
  params : List Id
  types : List Ty
  result : Ty
  pre : Env → Prop := fun _ => True

/-- The signature of a function without precondition. -/
@[simp] abbrev Signature.plain (tparams params : List Id) (types : List Ty) (result : Ty) :
    Signature :=
  ⟨tparams, params, types, result, fun _ => True⟩

/-- A table of signatures of the functions of the program that it types. -/
abbrev Sig := Id → Option Signature

/-- The empty table. -/
def Sig.empty : Sig := fun _ => none

/-- The table with the signature of `f`. -/
def Sig.extend (S : Sig) (f : Id) (s : Signature) : Sig := fun g =>
  if g = f then some s else S g

/-- The values `vs` have the types `As`, one by one. -/
inductive ArgsHaveTypes (O : Oracle) (P : Program) (env : Env) : List Value → List Ty → Prop
  | nil : ArgsHaveTypes O P env [] []
  | cons {v vs A As} : HasType O P env v A → ArgsHaveTypes O P env vs As →
      ArgsHaveTypes O P env (v :: vs) (A :: As)

/-- Values of the types are values of the tuple of the types. -/
theorem ArgsHaveTypes.haveTypes {O : Oracle} {P : Program} {env : Env}
    (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    ∀ {vs : List Value} {As : List Ty}, ArgsHaveTypes O P env vs As → HaveTypes O P env vs As
  | _, _, .nil => haveTypes_nil
  | _, _, .cons hv hvs => (haveTypes_cons hO hV).mpr ⟨hv, hvs.haveTypes hO hV⟩

theorem ArgsHaveTypes.length_eq {O : Oracle} {P : Program} {env : Env} :
    ∀ {vs : List Value} {As : List Ty}, ArgsHaveTypes O P env vs As → vs.length = As.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length_eq]

/-- The value that a binding binds. -/
def Binding.value : Binding → Value
  | .Binding _ v => v

/-- The functions of the table are total at their signatures: a call on values of the parameter
types returns a value of the result type, in the environment of the body, which binds the type
parameters to the type arguments of the call and the parameters to the arguments. -/
def SigSound (O : Oracle) (P : Program) (S : Sig) : Prop :=
  ∀ f s, S f = some s → s.params.length = s.types.length ∧ ∀ tps tenv vs,
    ArgsHaveTypes O P (.Env (bind_types s.tparams tps tenv) []) vs s.types →
    (∀ bs, bind_all s.params vs = .Ok bs → s.pre (.Env (bind_types s.tparams tps tenv) bs)) →
      ∃ bs r, bind_all s.params vs = .Ok bs ∧ (∃ fuel, call O.lowA P true fuel f tps tenv vs = .Ok r) ∧
        HasType O P (.Env (bind_types s.tparams tps tenv) bs) r s.result

theorem sigSound_empty {O : Oracle} {P : Program} : SigSound O P Sig.empty :=
  fun _ _ h => by cases h

/-- The calls that `C` allows, from the environments of which `I` holds, return values of the
result types on values of the parameter types. A recursive function assumes it of its calls on
arguments of a smaller measure, from the environments of its body. -/
def SigSoundIn (O : Oracle) (P : Program) (S : Sig) (I : Env → Prop)
    (C : Env → Id → List Value → Prop) : Prop :=
  ∀ f s, S f = some s → ∀ env tps vs, I env → C env f vs →
    ArgsHaveTypes O P (.Env (bind_types s.tparams tps (env_types env)) []) vs s.types →
    (∀ bs, bind_all s.params vs = .Ok bs →
      s.pre (.Env (bind_types s.tparams tps (env_types env)) bs)) →
      ∃ bs r, bind_all s.params vs = .Ok bs ∧
        (∃ fuel, call O.lowA P true fuel f tps (env_types env) vs = .Ok r) ∧
        HasType O P (.Env (bind_types s.tparams tps (env_types env)) bs) r s.result

theorem SigSound.in {O : Oracle} {P : Program} {S : Sig} (h : SigSound O P S)
    {I : Env → Prop} {C : Env → Id → List Value → Prop} : SigSoundIn O P S I C :=
  fun f s hf env tps vs _ _ hv hp => (h f s hf).2 tps (env_types env) vs hv hp

/-- `I` holds of an environment's extensions. -/
def Prepends (I : Env → Prop) : Prop := ∀ env x v, I env → I (env_bind env x v)

theorem bind_all_cons_inv {x : Id} {xs : List Id} {vs : List Value} {bs : List Binding}
    (h : bind_all (x :: xs) vs = .Ok bs) :
    ∃ v vs' bs', vs = v :: vs' ∧ bs = .Binding x v :: bs' ∧ bind_all xs vs' = .Ok bs' := by
  cases vs with
  | nil => simp [bind_all] at h
  | cons v vs' =>
    cases hb : bind_all xs vs' <;> simp only [bind_all, hb, reduceCtorEq, Result.Ok.injEq] at h
    exact ⟨v, vs', _, rfl, h.symm, hb⟩

theorem bind_all_exists : ∀ {xs : List Id} {vs : List Value}, xs.length = vs.length →
    ∃ bs, bind_all xs vs = .Ok bs
  | [], [], _ => ⟨[], by simp [bind_all]⟩
  | x :: _, v :: _, h => by
    obtain ⟨bs, hbs⟩ := bind_all_exists (by simpa using h)
    exact ⟨.Binding x v :: bs, by simp only [bind_all, hbs]⟩

theorem bind_all_mem : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    bind_all xs vs = .Ok bs → ∀ y w, .Binding y w ∈ bs → y ∈ xs
  | [], vs, bs, h, y, w, hm => by
    cases vs <;> simp [bind_all] at h
    subst h; cases hm
  | x :: xs, _, _, h, y, w, hm => by
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    rcases List.mem_cons.mp hm with h' | h'
    · cases h'; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (bind_all_mem hbs y w h')

theorem bind_all_values : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    bind_all xs vs = .Ok bs → bs.length = xs.length ∧ bs.map Binding.value = vs
  | [], vs, bs, h => by
    cases vs <;> simp [bind_all] at h
    subst h; simp
  | x :: xs, _, _, h => by
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    obtain ⟨h1, h2⟩ := bind_all_values hbs
    simp [h1, h2, Binding.value]

section
variable {O : Oracle} {P : Program}

/-- A value keeps a type in an environment that binds variables that aren't free in it. -/
theorem hasType_binds (hO : O.Sound) (hV : RespectsValues O) {tys : List TypeBinding} :
    ∀ {bs : List Binding} {r : Value} {A : Ty}, (∀ y w, .Binding y w ∈ bs → NotFree y A) →
      (HasType O P (.Env tys bs) r A ↔ HasType O P (.Env tys []) r A)
  | [], _, _, _ => Iff.rfl
  | .Binding y w :: bs, r, A, h => by
    have ih := hasType_binds hO hV (tys := tys) (bs := bs) (r := r) (A := A)
      fun y' w' hm => h y' w' (List.mem_cons_of_mem _ hm)
    have hy := h y w List.mem_cons_self
    exact ⟨fun ht => ih.mp (hasType_of_bind hO hV (env := .Env tys bs) hy ht),
      fun ht => hasType_bind hO hV (env := .Env tys bs) hy (ih.mpr ht)⟩

/-- The environment that binds the parameters to values of their types, which don't refer to
the parameters, is one of the context of the parameters. -/
theorem sat_of_bind_all (hO : O.Sound) (hV : RespectsValues O) {tys : List TypeBinding} :
    ∀ {xs : List Id} {vs : List Value} {bs : List Binding} {As : List Ty},
      bind_all xs vs = .Ok bs → (∀ x ∈ xs, ∀ A ∈ As, NotFree x A) →
      ArgsHaveTypes O P (.Env tys []) vs As → Sat O P (xs.zip As) (.Env tys bs)
  | [], _, _, _, _, _, _ => by simp [Sat]
  | x :: xs, _, _, _, h, hx, hv => by
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    cases hv with
    | cons hA hrest =>
      refine ⟨.Env tys bs', v, rfl,
        sat_of_bind_all hO hV hbs (fun y hy A hA => hx y (List.mem_cons_of_mem _ hy) A
          (List.mem_cons_of_mem _ hA)) hrest, ?_⟩
      exact (hasType_binds hO hV fun y w hm =>
        hx y (bind_all_mem h y w hm) _ List.mem_cons_self).mpr hA

/-- Arguments that reduce to values of their types evaluate to values of the types. -/
theorem reduces_args (hO : O.Sound) {env : Env} : ∀ {args : List Expr} {As : List Ty},
    args.length = As.length → (∀ a A, (a, A) ∈ args.zip As → Reduces O P env a A) →
    ∃ vs, EvalsList O P env args vs ∧ ArgsHaveTypes O P env vs As
  | [], [], _, _ => ⟨[], evalsList_nil, .nil⟩
  | a :: args, A :: As, hl, h => by
    obtain ⟨v, hv, ht⟩ := h a A (by simp)
    obtain ⟨vs, hvs, hts⟩ := reduces_args hO (args := args) (As := As) (by simpa using hl)
      fun a' A' h' => h a' A' (by simp [h'])
    exact ⟨v :: vs, evalsList_cons hO hv hvs, .cons ht hts⟩

/-- A call evaluates to what the function returns on the values of the arguments. -/
theorem evals_call (hO : O.Sound) {env : Env} {f : Id} {tps : List Ty} {args : List Expr}
    {vs : List Value} {r : Value} (hargs : EvalsList O P env args vs)
    (hk : ∃ fuel, call O.lowA P true fuel f tps (env_types env) vs = .Ok r) :
    Evals O P env (.FunctionInvocation f tps args) r := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨n, hn⟩ := hargs
  refine ⟨max n k, ?_⟩
  rw [eval, eval_list_mono hO (by omega) hn]
  exact (call_mono_all hO.toSoundRest.lowA (by omega) f tps (env_types env) vs).ok hk

/-- A call under a context, by the signature of the function, where the call is one that `C`
allows: the arguments' types `As'` give the values of the parameter types in the environment of
the body (where the type parameters are bound to the type arguments), and those of the result
type there, where the parameters are bound to the arguments, have the type `B'`. -/
theorem semTyped_call (hO : O.Sound) {S : Sig} {I Φ : Env → Prop}
    {C : Env → Id → List Value → Prop} (hS : SigSoundIn O P S I C) (hI : ∀ env, Φ env → I env)
    {Γ : List (Id × Ty)} {f : Id} {s : Signature} {tps : List Ty} {As' : List Ty} {B' : Ty}
    {args : List Expr} (hf : S f = some s) (hl : args.length = As'.length)
    (ha : ∀ a A, (a, A) ∈ args.zip As' → SemTypedIn O P Φ Γ a A)
    (hA : ∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
      ArgsHaveTypes O P (.Env (bind_types s.tparams tps (env_types env)) []) vs s.types)
    (hB : ∀ env, Sat O P Γ env → Φ env → ∀ vs bs r, EvalsList O P env args vs →
      bind_all s.params vs = .Ok bs →
      HasType O P (.Env (bind_types s.tparams tps (env_types env)) bs) r s.result →
      HasType O P env r B')
    (hP : ∀ env, Sat O P Γ env → Φ env → ∀ vs bs, EvalsList O P env args vs →
      bind_all s.params vs = .Ok bs → s.pre (.Env (bind_types s.tparams tps (env_types env)) bs))
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    SemTypedIn O P Φ Γ (.FunctionInvocation f tps args) B' := by
  intro env hs hφ
  obtain ⟨vs, hvs, hts⟩ := reduces_args hO hl fun a A h => ha a A h env hs hφ
  obtain ⟨bs, r, hbs, hk, hr⟩ :=
    hS f s hf env tps vs (hI env hφ) (hc env hs hφ vs hvs) (hA env hs hφ vs hts)
      (hP env hs hφ vs · hvs)
  exact ⟨r, evals_call hO hvs hk, hB env hs hφ vs bs r hvs hbs hr⟩

/-- The body of a function, reducing in the environment that binds the parameters to values,
gives the function's calls on these values their result. -/
theorem call_of_reduces (hO : O.Sound) {f : Id} {tparams params : List Id} {body : Expr} {B : Ty}
    (hdef : Defines P f tparams params body) {vs : List Value} {bs : List Binding}
    (hbs : bind_all params vs = .Ok bs) (tps : List Ty) (tenv : List TypeBinding)
    (hb : Reduces O P (.Env (bind_types tparams tps tenv) bs) body B) :
    ∃ bs r, bind_all params vs = .Ok bs ∧ (∃ fuel, call O.lowA P true fuel f tps tenv vs = .Ok r) ∧
      HasType O P (.Env (bind_types tparams tps tenv) bs) r B := by
  obtain ⟨r, hr, ht⟩ := hb
  exact ⟨bs, r, hbs, call_of_body hO hdef hbs hr, ht⟩

end

end Stainless.Typing
