/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic

/-!
# Algebraic data types

The meaning of an ADT type (`hasType_adt`): its values are the constructors of the sort, at the
type arguments, whose fields have the types of the constructor's, each with the earlier fields
bound, and of which the sort's invariant holds, when it has one.

The rules: the introduction of a constructor's value (`reduces_adt`), the selection of a field,
which has the field's type where the earlier fields are bound (`reduces_selector`), and the
test of a constructor (`evals_isConstructor`).
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- The program defines the constructor `c` of the sort `s` with these fields. -/
def Ctor (P : Program) (c s : Id) (fields : List Param) : Prop :=
  match P with
  | .Program _ cs _ _ _ _ => ∃ d, lookup_ctor cs c = .Ok (.Constructor d s fields)

/-- The program defines the sort `s` with these type parameters and this invariant. -/
def SortDef (P : Program) (s : Id) (tparams : List Id) (inv : Option Id) : Prop :=
  match P with
  | .Program _ _ ss _ _ _ => ∃ t eq, lookup_sort ss s = .Ok (.Sort t tparams inv eq)

/-- The invariant `f` holds of `v`: its call returns `true`, or a proposition that holds. -/
def InvariantHolds (O : Oracle) (P : Program) (f : Id) (args : List Ty)
    (tenv : List TypeBinding) (v : Value) : Prop :=
  ∃ r, (∃ fuel, call O.lowA P true fuel f args tenv [v] = .Ok r) ∧ ValueHolds O P r

section
variable {O : Oracle} {P : Program}

theorem invariantHolds_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O) {f : Id}
    {args : List Ty} {tenv : List TypeBinding} {v : Value} :
    O.DetA (.invariant_holds P f args tenv v) true ↔ InvariantHolds O P f args tenv v := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at this
    obtain ⟨fuel, r, hr, hh⟩ := this
    exact ⟨r, ⟨fuel, by rw [call_lowA]; exact hr⟩, valueHolds_of_fill hh⟩
  · rintro ⟨r, ⟨fuel, hr⟩, hh⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true]
    rw [call_lowA] at hr
    exact ⟨fuel, r, call_with_ok_mono (Oracle.ConsistentA.above_fill hqa) hr, hh.with hqa⟩

/-- The values of an ADT type. -/
theorem hasType_adt (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {s : Id} {args : List Ty} :
    HasType O P env v (.ADTType s args) ↔
      ∃ c vs fields tparams inv,
        v = .ADTV c (erase_all (O.resolve_all (env_types env) args)) vs ∧
        Ctor P c s fields ∧ SortDef P s tparams inv ∧
        ParamsHaveTypes O P (.Env (bind_types tparams args (env_types env)) []) vs fields ∧
        ∀ f, inv = some f → InvariantHolds O P f args (env_types env) v := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try cases this
    rename_i c tps vs
    dsimp only at this
    split at this
    · rename_i d s2 fields hc
      split at this
      · rename_i t tparams inv e hs
        cases inv with
        | none =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true] at this
          obtain ⟨⟨rfl, rfl⟩, hps⟩ := this
          exact ⟨c, vs, fields, tparams, none, rfl, ⟨d, hc⟩, ⟨t, e, hs⟩,
            (Oracle.fillA_true rfl).mp hps, fun f hf => by cases hf⟩
        | some g =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          obtain ⟨⟨rfl, rfl⟩, hps, hinv⟩ := this
          refine ⟨c, vs, fields, tparams, some g, rfl, ⟨d, hc⟩, ⟨t, e, hs⟩,
            (Oracle.fillA_true rfl).mp hps, ?_⟩
          rintro f ⟨rfl⟩
          exact (invariantHolds_iff hO hV).mp ((Oracle.fillA_true rfl).mp hinv)
      · cases this
    · cases this
  · rintro ⟨c, vs, fields, tparams, inv, rfl, ⟨d, hc⟩, ⟨t, e, hs⟩, hps, hinv⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith, hc, hs]
    rw [hqa _ _ hps]
    cases inv with
    | none => simp
    | some f => simp [hqa _ _ ((invariantHolds_iff hO hV).mpr (hinv f rfl))]

/-! ## Introduction -/

/-- The constructor's value: the type arguments are resolved in the environment and erased. -/
def adtValue (O : Oracle) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) : Value :=
  .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs

/-- ADT introduction: a constructor applied to arguments of its fields' types, each with the
earlier fields bound, of which the sort's invariant holds, when it has one. -/
theorem reduces_adt (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {c s : Id}
    {tps : List Ty} {args : List Expr}
    {vs : List Value} {fields : List Param} {tparams : List Id} {inv : Option Id}
    (hargs : EvalsList O P env args vs) (hc : Ctor P c s fields) (hs : SortDef P s tparams inv)
    (hfields : ParamsHaveTypes O P (.Env (bind_types tparams tps (env_types env)) []) vs fields)
    (hinv : ∀ f, inv = some f →
      InvariantHolds O P f tps (env_types env) (adtValue O env c tps vs)) :
    Reduces O P env (.ADT c tps args) (.ADTType s tps) := by
  refine ⟨adtValue O env c tps vs, ?_,
    (hasType_adt hO hV).mpr ⟨c, vs, fields, tparams, inv, rfl, hc, hs, hfields, hinv⟩⟩
  obtain ⟨n, hn⟩ := hargs
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨d, hc⟩ := hc
  obtain ⟨t, e, hs⟩ := hs
  cases inv with
  | none =>
    refine ⟨n, ?_⟩
    rw [eval, hn]
    simp only [construct, hc, hs, adtValue, Oracle.lowA_resolve_all]
  | some f =>
    obtain ⟨r, ⟨k, hk⟩, hh⟩ := hinv f rfl
    refine ⟨max n k, ?_⟩
    rw [eval, eval_list_mono hO (by omega) hn]
    have hk' := (call_mono_all hO.toSoundRest.lowA (Int.le_max_right n k) f tps (env_types env) _).ok hk
    simp only [adtValue] at hk'
    simp only [construct, hc, hs, Oracle.lowA_resolve_all, hk', adtValue]
    cases r <;> simp only [ValueHolds] at hh <;> try cases hh
    all_goals rfl

/-! ## Elimination -/

/-- The type of the field `sel`. -/
def field_type : List Param → Id → Option Ty
  | [], _ => none
  | .Param f t :: fs, sel => if f = sel then some t else field_type fs sel

/-- The environment of the type of the field `sel`: the earlier fields are bound. -/
def field_env : Env → List Param → List Value → Id → Env
  | env, .Param f _ :: fs, v :: vs, sel =>
    if f = sel then env else field_env (env_bind env f v) fs vs sel
  | env, _, _, _ => env

/-- A field of values of the fields' types has its type, where the earlier fields are bound. -/
theorem select_field_hasType (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    ∀ {fields : List Param} {vs : List Value} {env : Env} {sel : Id}
    {t : Ty}, ParamsHaveTypes O P env vs fields → field_type fields sel = some t →
    ∃ v, select_field fields vs sel = .Ok v ∧ HasType O P (field_env env fields vs sel) v t
  | [], _, _, _, _, _, h => by simp [field_type] at h
  | .Param f u :: fs, [], env, _, _, h, _ => by
    obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs h
    simp [Oracle.rhsWith] at hqa
  | .Param f u :: fs, v :: vs, env, sel, t, h, hf => by
    obtain ⟨h1, h2⟩ := (paramsHaveTypes_cons hO hV).mp h
    simp only [field_type] at hf
    simp only [select_field, field_env]
    by_cases e : f = sel
    · simp only [e, ite_true, Option.some.injEq] at hf
      subst hf
      simp only [e, dite_true, ite_true]
      exact ⟨v, rfl, h1⟩
    · simp only [e, ite_false] at hf
      simp only [e, dite_false, ite_false]
      exact select_field_hasType hO hV h2 hf

/-- The selection of a field of a constructor's value. -/
theorem evals_selector {env : Env} {e : Expr} {c s : Id} {tps : List Ty} {vs : List Value}
    {fields : List Param} {sel : Id} {v : Value} (he : Evals O P env e (.ADTV c tps vs))
    (hc : Ctor P c s fields) (hv : select_field fields vs sel = .Ok v) :
    Evals O P env (.ADTSelector e sel) v := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨d, hc⟩ := hc
  refine ⟨n, ?_⟩
  rw [eval, hn]
  simp only [hc, hv]

/-- ADT elimination: the selection of a field of a constructor's value of an ADT type returns a
value of the field's type, in the environment of the sort's type arguments where the earlier
fields are bound. -/
theorem reduces_selector (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env}
    {e : Expr} {c s s' : Id} {tps args : List Ty}
    {vs : List Value} {fields : List Param} {tparams : List Id} {inv : Option Id} {sel : Id}
    {t : Ty} (he : Evals O P env e (.ADTV c tps vs))
    (ht : HasType O P env (.ADTV c tps vs) (.ADTType s args))
    (hc : Ctor P c s' fields) (hs : SortDef P s tparams inv)
    (hsel : field_type fields sel = some t) :
    ∃ v, Evals O P env (.ADTSelector e sel) v ∧
      HasType O P
        (field_env (.Env (bind_types tparams args (env_types env)) []) fields vs sel) v t := by
  obtain ⟨c', vs', fields', tparams', inv', hv, hc', hs', hps, -⟩ := (hasType_adt hO hV).mp ht
  cases hv
  have hf : fields' = fields ∧ tparams' = tparams := by
    obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
    obtain ⟨d, hc⟩ := hc
    obtain ⟨d', hc'⟩ := hc'
    obtain ⟨t1, e1, hs⟩ := hs
    obtain ⟨t2, e2, hs'⟩ := hs'
    rw [hc] at hc'; rw [hs] at hs'
    cases hc'; cases hs'
    exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨v, hv, hvt⟩ := select_field_hasType hO hV hps hsel
  exact ⟨v, evals_selector he hc hv, hvt⟩

/-- The test of a constructor. -/
theorem evals_isConstructor {env : Env} {e : Expr} {c d : Id} {tps : List Ty}
    {vs : List Value} (he : Evals O P env e (.ADTV d tps vs)) :
    Evals O P env (.IsConstructor e c) (.BoolV (decide (c = d))) := by
  obtain ⟨n, hn⟩ := he
  exact ⟨n, by rw [eval, hn]⟩

end

end Stainless.Typing
