/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrows
import Stainless.Typing.Functions

/-!
# Calls to the functions of a program

The judgment types a call to a function of the program by the function's signature, from a
table of signatures (`Sig`). The table is sound (`SigSound`) when every call of a function of
the table on a value of its parameter type returns a value of its result type. That is the
totality of the function, which the judgment doesn't prove of a recursive function: SystemFR's
rule for recursive functions (`callReduces_fix`) proves it, by a measure. `sigSound_extend` in
`Typing/Judgment.lean` proves it of a function whose body the judgment types under the
signatures of the functions defined before it.

The signatures are of monomorphic functions of one parameter, of primitive types, whose values
don't depend on the environment.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- A table of signatures: the type of the parameter and of the result of the functions of the
program that it types. -/
abbrev Sig := Id → Option (Ty × Ty)

/-- The empty table. -/
def Sig.empty : Sig := fun _ => none

/-- The table with the signature of `f`. -/
def Sig.extend (S : Sig) (f : Id) (A B : Ty) : Sig := fun g => if g = f then some (A, B) else S g

/-- The functions of the table are total at their signatures: a call on a value of the parameter
type returns a value of the result type. -/
def SigSound (O : Oracle) (P : Program) (S : Sig) : Prop :=
  ∀ f A B, S f = some (A, B) → Prim A ∧ Prim B ∧
    ∀ tenv v, HasType O P (.Env [] []) v A →
      ∃ r, (∃ fuel, call O P fuel f [] tenv [v] = .Ok r) ∧ HasType O P (.Env [] []) r B

theorem sigSound_empty {O : Oracle} {P : Program} : SigSound O P Sig.empty :=
  fun _ _ _ h => by cases h

/-- The calls that `C` allows, from the environments of which `I` holds, return values of the
result types on values of the parameter types. A recursive function assumes it of its calls on
arguments of a smaller measure, from the environments of its body. -/
def SigSoundIn (O : Oracle) (P : Program) (S : Sig) (I : Env → Prop)
    (C : Env → Id → Value → Prop) : Prop :=
  ∀ f A B, S f = some (A, B) → Prim A ∧ Prim B ∧
    ∀ env v, I env → C env f v → HasType O P (.Env [] []) v A →
      ∃ r, (∃ fuel, call O P fuel f [] (env_types env) [v] = .Ok r) ∧
        HasType O P (.Env [] []) r B

theorem SigSound.in {O : Oracle} {P : Program} {S : Sig} (h : SigSound O P S)
    {I : Env → Prop} {C : Env → Id → Value → Prop} : SigSoundIn O P S I C :=
  fun f A B hf => let ⟨hA, hB, hc⟩ := h f A B hf; ⟨hA, hB, fun _ v _ _ hv => hc _ v hv⟩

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
allows. -/
theorem semTyped_call (hO : O.Sound) {S : Sig} {I Φ : Env → Prop}
    {C : Env → Id → Value → Prop} (hS : SigSoundIn O P S I C) (hI : ∀ env, Φ env → I env)
    {Γ : List (Id × Ty)} {f : Id} {A B : Ty} {a : Expr} (hf : S f = some (A, B))
    (ha : SemTypedIn O P Φ Γ a A)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env a v → C env f v) :
    SemTypedIn O P Φ Γ (.FunctionInvocation f [] [a]) B := by
  intro env hs hφ
  obtain ⟨hA, hB, hcall⟩ := hS f A B hf
  obtain ⟨av, hav, hav'⟩ := ha env hs hφ
  obtain ⟨r, hk, hr⟩ := hcall env av (hI env hφ) (hc env hs hφ av hav) (hA.hasType_env hav')
  exact ⟨r, evals_call hO (evalsList_cons hO hav evalsList_nil) hk, hB.hasType_env hr⟩

/-- The body of a function of one parameter, reducing in the environment that binds the
parameter to a value, gives the function's calls on that value their result. -/
theorem call_of_reduces (hO : O.Sound) {f x : Id} {body : Expr} {B : Ty}
    (hdef : Defines P f [] [x] body) (hB : Prim B) (tenv : List TypeBinding) {v : Value}
    (hb : Reduces O P (.Env [] [.Binding x v]) body B) :
    ∃ r, (∃ fuel, call O P fuel f [] tenv [v] = .Ok r) ∧ HasType O P (.Env [] []) r B := by
  obtain ⟨r, hr, ht⟩ := hb
  refine ⟨r, call_of_body hO hdef (bs := [.Binding x v]) (by simp [bind_all]) ?_,
    hB.hasType_env ht⟩
  simpa [bind_types] using hr

end

end Stainless.Typing
