/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrows
import Stainless.Typing.Functions

/-!
# Calls to the functions of a program

The judgment types a call to a function of the program by the function's signature, from a
table of signatures (`Sig`). The table is sound (`SigSound`) when every call of a function of
the table on a value of its parameter type returns a value of its result type, in the
environment of the body, which binds the type parameters to the call's type arguments. That is
the totality of the function. `sigSound_extend` in `Typing/Judgment.lean` proves it of a
function whose body the judgment types under the signatures of the functions defined before it,
and `sigSound_rec` in `Typing/Recursion.lean` of a group of recursive functions.

The signatures are of functions of one parameter. The call rule (`semTyped_call`) relates the
argument's type and the call's type to the signature's types in the environment of the body:
for primitive types they are the same (`Typed.callPrim`), and for a polymorphic function they
are the same up to the instantiation of the type parameters (`Typed.callInst`, by
`Typing/Instances.lean`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- A table of signatures: the type parameters, and the type of the parameter and of the result,
of the functions of the program that it types. -/
abbrev Sig := Id → Option (List Id × Ty × Ty)

/-- The empty table. -/
def Sig.empty : Sig := fun _ => none

/-- The table with the signature of `f`. -/
def Sig.extend (S : Sig) (f : Id) (tparams : List Id) (A B : Ty) : Sig := fun g =>
  if g = f then some (tparams, A, B) else S g

/-- The functions of the table are total at their signatures: a call on a value of the parameter
type returns a value of the result type, where the type parameters are bound to the type
arguments of the call. -/
def SigSound (O : Oracle) (P : Program) (S : Sig) : Prop :=
  ∀ f tparams A B, S f = some (tparams, A, B) → ∀ tps tenv v,
    HasType O P (.Env (bind_types tparams tps tenv) []) v A →
      ∃ r, (∃ fuel, call O P fuel f tps tenv [v] = .Ok r) ∧
        HasType O P (.Env (bind_types tparams tps tenv) []) r B

theorem sigSound_empty {O : Oracle} {P : Program} : SigSound O P Sig.empty :=
  fun _ _ _ _ h => by cases h

/-- The calls that `C` allows, from the environments of which `I` holds, return values of the
result types on values of the parameter types. A recursive function assumes it of its calls on
arguments of a smaller measure, from the environments of its body. -/
def SigSoundIn (O : Oracle) (P : Program) (S : Sig) (I : Env → Prop)
    (C : Env → Id → Value → Prop) : Prop :=
  ∀ f tparams A B, S f = some (tparams, A, B) → ∀ env tps v, I env → C env f v →
    HasType O P (.Env (bind_types tparams tps (env_types env)) []) v A →
      ∃ r, (∃ fuel, call O P fuel f tps (env_types env) [v] = .Ok r) ∧
        HasType O P (.Env (bind_types tparams tps (env_types env)) []) r B

theorem SigSound.in {O : Oracle} {P : Program} {S : Sig} (h : SigSound O P S)
    {I : Env → Prop} {C : Env → Id → Value → Prop} : SigSoundIn O P S I C :=
  fun f tparams A B hf env tps v _ _ hv => h f tparams A B hf tps (env_types env) v hv

section
variable {O : Oracle} {P : Program}

/-- A call evaluates to what the function returns on the values of the arguments. -/
theorem evals_call (hO : O.Sound) {env : Env} {f : Id} {tps : List Ty} {args : List Expr}
    {vs : List Value} {r : Value} (hargs : EvalsList O P env args vs)
    (hk : ∃ fuel, call O P fuel f tps (env_types env) vs = .Ok r) :
    Evals O P env (.FunctionInvocation f tps args) r := by
  obtain ⟨k, hk⟩ := hk
  obtain ⟨n, hn⟩ := hargs
  refine ⟨max n k, ?_⟩
  rw [eval, eval_list_mono hO (by omega) hn]
  exact (call_mono_all hO (by omega) f tps (env_types env) vs).ok hk

/-- A call under a context, by the signature of the function, where the call is one that `C`
allows: the argument's type `A'` gives the values of the parameter type `A` in the environment of
the body (where the type parameters are bound to the type arguments), and those of the result
type `B` there have the type `B'`. -/
theorem semTyped_call (hO : O.Sound) {S : Sig} {I Φ : Env → Prop}
    {C : Env → Id → Value → Prop} (hS : SigSoundIn O P S I C) (hI : ∀ env, Φ env → I env)
    {Γ : List (Id × Ty)} {f : Id} {tparams : List Id} {tps : List Ty} {A B A' B' : Ty}
    {a : Expr} (hf : S f = some (tparams, A, B)) (ha : SemTypedIn O P Φ Γ a A')
    (hA : ∀ env, Sat O P Γ env → Φ env → ∀ v, HasType O P env v A' →
      HasType O P (.Env (bind_types tparams tps (env_types env)) []) v A)
    (hB : ∀ env, Sat O P Γ env → Φ env → ∀ r,
      HasType O P (.Env (bind_types tparams tps (env_types env)) []) r B → HasType O P env r B')
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env a v → C env f v) :
    SemTypedIn O P Φ Γ (.FunctionInvocation f tps [a]) B' := by
  intro env hs hφ
  obtain ⟨av, hav, hav'⟩ := ha env hs hφ
  obtain ⟨r, hk, hr⟩ :=
    hS f tparams A B hf env tps av (hI env hφ) (hc env hs hφ av hav) (hA env hs hφ av hav')
  exact ⟨r, evals_call hO (evalsList_cons hO hav evalsList_nil) hk, hB env hs hφ r hr⟩

/-- The body of a function of one parameter, reducing in the environment that binds the
parameter to a value, gives the function's calls on that value their result. -/
theorem call_of_reduces (hO : O.Sound) (hV : RespectsValues O) {f x : Id}
    {tparams : List Id} {body : Expr} {B : Ty} (hdef : Defines P f tparams [x] body)
    (hx : NotFree x B) (tps : List Ty) (tenv : List TypeBinding) {v : Value}
    (hb : Reduces O P (.Env (bind_types tparams tps tenv) [.Binding x v]) body B) :
    ∃ r, (∃ fuel, call O P fuel f tps tenv [v] = .Ok r) ∧
      HasType O P (.Env (bind_types tparams tps tenv) []) r B := by
  obtain ⟨r, hr, ht⟩ := hb
  exact ⟨r, call_of_body hO hdef (bs := [.Binding x v]) (by simp [bind_all]) hr,
    hasType_of_bind hO hV (env := .Env (bind_types tparams tps tenv) []) hx ht⟩

end

end Stainless.Typing
