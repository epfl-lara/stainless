/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Lambdas
import Stainless.Typing.ADTs

/-!
# Data types in the judgment

The open rules for the values of monomorphic sorts without invariants: a constructor applied to
arguments of its fields' types (`semTyped_adt`), the test of a constructor (`semTyped_isCtor`),
and the selection of a field where the test of its constructor holds (`semTyped_field`), which
the condition of an `if` gives its branch.

The fields' types are ones whose values don't depend on the environment (`Closed`): the
primitive types (`Prim.closed`), and the monomorphic sorts without invariants
(`closed_adt`), so a sort's fields may be of the sort itself, as a list's tail is. The fields'
types then don't refer to the earlier fields, and a field selected from a value has its type in
every environment.
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- The values of `T` don't depend on the environment. -/
def Closed (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env env' v, HasType O P env v T → HasType O P env' v T

section
variable {O : Oracle} {P : Program}

theorem Prim.closed {A : Ty} (h : Prim A) : Closed O P A := fun _ _ _ hv => h.hasType_env hv

theorem sortDef_unique {s : Id} {tparams tparams' : List Id} {inv inv' : Option Id}
    (h : SortDef P s tparams inv) (h' : SortDef P s tparams' inv') :
    tparams = tparams' ∧ inv = inv' := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨t, e, hs⟩ := h
  obtain ⟨t', e', hs'⟩ := h'
  rw [hs] at hs'
  cases hs'
  exact ⟨rfl, rfl⟩

/-- The values of a monomorphic sort without an invariant don't depend on the environment. -/
theorem closed_adt (hO : O.Sound) {s : Id} (hs : SortDef P s [] none) :
    Closed O P (.ADTType s []) := by
  intro env env' v h
  obtain ⟨c, vs, fields, tparams, inv, rfl, hc, hs', hps, -⟩ := hasType_adt.mp h
  obtain ⟨rfl, rfl⟩ := sortDef_unique hs' hs
  refine hasType_adt.mpr ⟨c, vs, fields, [], none, ?_, hc, hs, ?_, fun f hf => by cases hf⟩
  · rw [resolve_nil hO, resolve_nil hO]
  · simpa [bind_types] using hps

/-- Values of closed types have the types of parameters of these types. -/
theorem paramsHaveTypes_closed : ∀ {fields : List Param} {env env' : Env} {vs : List Value},
    (∀ A ∈ param_types fields, Closed O P A) → ArgsHaveTypes O P env vs (param_types fields) →
      ParamsHaveTypes O P env' vs fields
  | [], _, _, _, _, h => by cases h; exact paramsHaveTypes_nil
  | .Param x A :: fields, env, env', _, hcl, h => by
    simp only [param_types] at h hcl
    cases h with
    | cons hv hvs =>
      exact paramsHaveTypes_cons.mpr ⟨hcl A List.mem_cons_self _ _ _ hv,
        paramsHaveTypes_closed (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) hvs⟩

/-- ADT introduction under a context: a constructor of a monomorphic sort without an invariant,
applied to arguments of its fields' types, which are closed. -/
theorem semTyped_adt (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {c s : Id}
    {fields : List Param} {args : List Expr} (hc : Ctor P c s fields) (hs : SortDef P s [] none)
    (hcl : ∀ A ∈ param_types fields, Closed O P A) (hl : args.length = fields.length)
    (ha : ∀ a A, (a, A) ∈ args.zip (param_types fields) → SemTypedIn O P Φ Γ a A) :
    SemTypedIn O P Φ Γ (.ADT c [] args) (.ADTType s []) := by
  intro env hs' hφ
  obtain ⟨vs, hvs, hts⟩ := reduces_args hO (hl.trans (param_types_length _).symm)
    fun a A h => ha a A h env hs' hφ
  exact reduces_adt hO hvs hc hs (paramsHaveTypes_closed hcl hts) fun f hf => by cases hf

/-- The test of a constructor, under a context. -/
theorem semTyped_isCtor {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {c s : Id}
    {args : List Ty} (he : SemTypedIn O P Φ Γ e (.ADTType s args)) :
    SemTypedIn O P Φ Γ (.IsConstructor e c) .BooleanType := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := he env hs hφ
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := hasType_adt.mp ht
  exact ⟨_, evals_isConstructor hv, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- ADT elimination under a context: the selection of a field of a constructor, where the test
of the constructor holds, has the field's type, which is closed. -/
theorem semTyped_field (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr}
    {c s s' sel : Id} {inv : Option Id} {fields : List Param} {t : Ty}
    (he : SemTypedIn O P Φ Γ e (.ADTType s [])) (hs : SortDef P s [] inv)
    (hc : Ctor P c s' fields) (hsel : field_type fields sel = some t) (hcl : Closed O P t)
    (hk : ∀ env, Sat O P Γ env → Φ env → Evals O P env (.IsConstructor e c) (.BoolV true)) :
    SemTypedIn O P Φ Γ (.ADTSelector e sel) t := by
  intro env hs' hφ
  obtain ⟨v, hv, ht⟩ := he env hs' hφ
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := hasType_adt.mp ht
  have hcd := Evals.unique hO (hk env hs' hφ) (evals_isConstructor hv)
  have hcd' : c = d := of_decide_eq_true (Value.BoolV.inj hcd).symm
  subst hcd'
  obtain ⟨w, hw, hwt⟩ := reduces_selector hv ht hc hs hsel
  exact ⟨w, hw, hcl _ _ _ hwt⟩

end

end Stainless.Typing
