/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Heap

namespace XLang.Runtime
open SExpr

structure Klass where
  id : String
  parents : List String
  fields : List (String × Bool)
  captured : Env

structure Context where
  functions : List Decl := []
  before : Heap := #[]
  classes : List Klass := []
  symbols : List (String × String) := []

def classId (t : SExpr) : Except String String := do
  match t.view with
  | ("class-type", .atom id :: _) | ("local-class-type", .atom id :: _) => return id
  | _ => throw "expected class type"

def Context.extendClasses (ctx : Context) (defs : List SExpr) (env : Env) : Except String Context := do
  let mut cs := ctx.classes
  let mut fs := ctx.functions
  for d in defs do
    let (_, .atom id :: _ :: .list parents :: .list fields :: rest) := d.view
      | throw "invalid class"
    if let [.list methods, _, _] := rest then fs := (← methods.mapM declaration) ++ fs
    let members ← fields.mapM fun field => do
      let ("val", [.atom x, _, .list flags]) := field.view | throw "expected field"
      return (x, flags.any fun flag => flag.view.1 == "is-var")
    cs := ⟨id, ← parents.mapM classId, members, env⟩ :: cs
  return { ctx with classes := cs, functions := fs }

def Context.create (p : Program) : Except String Context := do
  let symbols := p.identifiers.filterMap fun row =>
    match row.items with
    | [.atom id, _, _, .atom sym] => some (id,sym)
    | _ => none
  let ctx : Context := { functions := ← p.functions, symbols }
  ctx.extendClasses (p.definitions 3) []

def Context.classOf (ctx : Context) (id : String) : Exec Klass := do
  let some c := ctx.classes.find? (·.id == id) | throw (.unsupported s!"missing class {id}")
  return c

/-- A walk up a single-inheritance chain, starting at the receiver. -/
def ancestors (ctx : Context) (id : String) : Exec (List String) := do
  let mut chain := []
  let mut current := id
  for _ in [:ctx.classes.length + 1] do
    chain := current :: chain
    let c ← ctx.classOf current
    match c.parents with
    | [] => return chain.reverse
    | [p] => current := p
    | _ => throw (.unsupported "mixin linearization")
  throw (.stuck "cyclic inheritance")

def object (v : Value) : Exec (String × List Value) := do
  let raw ← match v with
    | .ref i => load i
    | x => pure x
  let .data id fields := raw | throw (.stuck "expected class instance")
  return (id, fields)

def instanceOf (ctx : Context) (v : Value) (tp : SExpr) : Exec Bool := do
  let id ← checked (classId tp)
  let (actual, _) ← object v
  if actual == id then return true
  return (← ancestors ctx actual).contains id

def makeObject (ctx : Context) (tp : SExpr) (args : List Value) : Exec Value := do
  let id ← checked (classId tp)
  let c ← ctx.classOf id
  unless args.length == c.fields.length do throw (.stuck "constructor arity")
  let v := Value.data id args
  if c.fields.any Prod.snd then return .ref (← allocate v)
  return v

def fieldAccess (ctx : Context) (v : Value) (id : String) (rhs : Option Value) : Exec Value := do
  let (owner, values) ← object v
  let c ← ctx.classOf owner
  let some i := c.fields.findIdx? (·.1 == id) | throw (.unsupported s!"field {id} in {owner}")
  match rhs with
  | none => atIndex values i
  | some x =>
    let .ref addr := v | throw (.stuck "field of immutable value")
    unless c.fields[i]?.any Prod.snd do throw (.stuck "immutable field")
    store addr (.data owner (values.set i x))
    return .unit

def methodOwner (f : Decl) : Option String :=
  f.flags.findSome? fun flag =>
    match flag.view with
    | ("is-method-of", [.atom id]) => some id
    | _ => none

/-- Overrides share symbol references. Display names alone are ambiguous. -/
def methodAt (ctx : Context) (method id : String) : Option (String × Env) := do
  let target := ctx.symbols.lookup method
  let c ← ctx.classes.find? (·.id == id)
  let f ← ctx.functions.find? fun f =>
    (f.id == method || (target.isSome && ctx.symbols.lookup f.id == target)) &&
    (methodOwner f == some id || (f.id == method && methodOwner f == none))
  return (f.id, c.captured)

def resolveMethod (ctx : Context) (method : String) (chain : List String) :=
  chain.findSome? (methodAt ctx method)

def dispatch (ctx : Context) (v : Value) (method : String) : Exec (String × Env) := do
  let (receiver, _) ← object v
  let some (target, captured) := resolveMethod ctx method (← ancestors ctx receiver)
    | throw (.unsupported s!"method {method} of {receiver}")
  return (target, ("",v) :: captured)

/-- Run the finalizer on normal exit, early return and program exceptions.
An interpreter failure is never converted to a catchable exception. -/
def finalize (action : Exec Value) (last : Exec Unit) : Exec Value := do
  let result ← try pure (Except.ok (← action)) catch signal => pure (Except.error signal)
  match result with
  | .ok v => last; return v
  | .error signal =>
    match signal with
    | .thrown _ | .returned _ => last; throw signal
    | _ => throw signal

end XLang.Runtime
