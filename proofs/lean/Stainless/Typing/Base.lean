/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic

/-!
# Base types and type parameters

The values of the integer, Boolean and unit types, with their literals, and the meaning of a
type parameter: the type that the environment binds it to, read in the environment of that
binding. A type environment is thus SystemFR's interpretation of type variables, as types
closed by their own environments, and a rule that holds for all bindings of a type parameter is
one of a polymorphic type.
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable {O : Oracle} {P : Program}

theorem hasType_int {env : Env} {v : Value} :
    HasType O P env v .IntegerType ↔ ∃ n, v = .IntV n := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, prim_has_type] at this
    cases v <;> first | exact ⟨_, rfl⟩ | cases this
  · rintro ⟨n, rfl⟩
    exact Oracle.DetA.leaf fun _ _ => rfl

theorem hasType_bool {env : Env} {v : Value} :
    HasType O P env v .BooleanType ↔ ∃ b, v = .BoolV b := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, prim_has_type] at this
    cases v <;> first | exact ⟨_, rfl⟩ | cases this
  · rintro ⟨b, rfl⟩
    exact Oracle.DetA.leaf fun _ _ => rfl

theorem hasType_unit {env : Env} {v : Value} : HasType O P env v .UnitType ↔ v = .UnitV := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp only [Oracle.rhsWith, prim_has_type] at this
    cases v <;> first | rfl | cases this
  · rintro rfl
    exact Oracle.DetA.leaf fun _ _ => rfl

theorem reduces_int {env : Env} {i : Int} : Reduces O P env (.IntegerLiteral i) .IntegerType :=
  ⟨.IntV i, ⟨0, by rw [eval]⟩, hasType_int.mpr ⟨i, rfl⟩⟩

theorem reduces_bool {env : Env} {b : Bool} :
    Reduces O P env (.BooleanLiteral b) .BooleanType :=
  ⟨.BoolV b, ⟨0, by rw [eval]⟩, hasType_bool.mpr ⟨b, rfl⟩⟩

theorem reduces_unit {env : Env} : Reduces O P env .UnitLiteral .UnitType :=
  ⟨.UnitV, ⟨0, by rw [eval]⟩, hasType_unit.mpr rfl⟩

/-- A type parameter has the values of the type that the environment binds it to, read in the
environment of the binding. -/
theorem hasType_typeParameter {env : Env} {v : Value} {x y : Id} {u : Ty}
    {uenv : List TypeBinding} (hx : lookup_type (env_types env) x = some (.TypeBinding y u uenv)) :
    HasType O P env v (.TypeParameter x) ↔ HasType O P (.Env uenv []) v u := by
  constructor
  · intro h; exact Oracle.DetA.of_rhs h fun qa => (Oracle.rhsWith_tparam qa hx).symm
  · intro h; exact Oracle.DetA.of_rhs h fun qa => Oracle.rhsWith_tparam qa hx

end

end Stainless.Typing
