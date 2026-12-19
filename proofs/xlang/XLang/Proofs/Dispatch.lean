/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Objects

/-!
Specialize method dispatch for a closed set of receiver classes. The supplied
chains contain receiver and ancestors in resolution order. The generated
branches contain direct call targets with the defining class's environment.
-/
namespace XLang.Runtime

abbrev Hierarchy := List (String × List String)
abbrev Targets := List (String × Option (String × Env))

def specialize (ctx : Context) (method : String) (classes : Hierarchy) : Targets :=
  classes.map fun (id, chain) => (id, resolveMethod ctx method chain)

/-- A missing implementation shadows later branches, as in dynamic lookup.
The statement includes captured bindings of local classes. -/
theorem specialize_eq (ctx : Context) (method : String) (classes : Hierarchy) (id : String) :
    ((specialize ctx method classes).lookup id).join =
    (classes.lookup id).bind (resolveMethod ctx method) := by
  induction classes with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨tag, chain⟩ := pair
    simp only [specialize, List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact ih

theorem direct_call_eq (ctx : Context) (method : String) (classes : Hierarchy)
    (id : String) (chain : List String) (h : classes.lookup id = some chain)
    (call : Option (String × Env) → Exec Value) :
    call ((specialize ctx method classes).lookup id).join =
      call (resolveMethod ctx method chain) := by
  rw [specialize_eq, h]
  rfl

end XLang.Runtime
