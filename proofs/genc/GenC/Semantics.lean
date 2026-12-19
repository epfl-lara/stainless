/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.Language

namespace GenC

inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | ptr (address : Nat)
  | buffer (base length : Nat)
  | record (fields : List (Id × Value))
  | uninitialized
  deriving BEq, Repr, Inhabited

inductive Signal where
  | exhausted
  | undefined (reason : String)
  | unsupported (reason : String)
  | assertion
  | returned (v : Value)
  | brk | cont
  deriving Repr, BEq

abbrev Env := List (Id × Nat)

structure Store where
  locals : Env := []
  memory : Array Value := #[]
  deriving Repr, Inhabited

abbrev Exec := ExceptT Signal (StateM Store)
abbrev Eval := Expr → Exec Value

def allocate (value : Value) : Exec Nat := do
  let s ← get
  set { s with memory := s.memory.push value }
  return s.memory.size

def load (a : Nat) : Exec Value := ExceptT.mk fun s =>
  match s.memory[a]? with
  | none => (.error (.undefined "invalid address"), s)
  | some .uninitialized => (.error (.undefined "uninitialized read"), s)
  | some v => (.ok v, s)

def store (a : Nat) (v : Value) : Exec Unit := ExceptT.mk fun s =>
  if h : a < s.memory.size then
    (.ok (), { s with memory := s.memory.set a v })
  else (.error (.undefined "invalid address"), s)

def buffer (xs : List Value) : Exec Value := do
  let s ← get
  set { s with memory := s.memory ++ xs.toArray }
  return .buffer s.memory.size xs.length

private def expectInt : Value → Exec Int
  | .int i => if XLang.GenC.fits i then pure i else throw (.undefined "out of int32 range")
  | _ => throw (.undefined "expected int32")

private def expectBool : Value → Exec Bool
  | .bool b => pure b
  | _ => throw (.undefined "expected bool")

private def checkType (t : Ty) (v : Value) : Exec Unit := do
  match t, v with
  | .other, _ => throw (.unsupported "type")
  | .i32, _ => discard (expectInt v)
  | .bool, .bool _ | .unit, .unit | .record, .record _
  | .array, .buffer .. | .pointer, .ptr _ | .pointer, .buffer .. => pure ()
  | _, _ => throw (.undefined "type mismatch")

private def declare (x : Id) (v : Value) : Exec Unit := do
  let a ← allocate v
  modify fun s => { s with locals := (x, a) :: s.locals }

/-- Scope exit removes bindings but preserves changes through shared addresses,
    including when control leaves via break, continue or return. -/
private def scope (env : Env) (action : Exec Value) : Exec Value := do
  let saved := (← get).locals
  modify fun s => { s with locals := env }
  try action
  finally modify fun s => { s with locals := saved }

def address (ev : Eval) : Expr → Exec Nat
  | .var x => do
    let some addr := (← get).locals.lookup x | throw (.undefined "unbound variable")
    return addr
  | .deref p => do
    let .ptr a ← ev p | throw (.undefined "expected pointer")
    return a
  | .index a i => do
    let .buffer base len ← ev a | throw (.unsupported "indexing a non-buffer")
    let n ← expectInt (← ev i)
    unless 0 ≤ n && n.toNat < len do throw (.undefined "array index out of bounds")
    return base + n.toNat
  | _ => throw (.unsupported "lvalue")

/-- Comparisons produce booleans. Arithmetic uses the int32 domain of the
    XLang agreement proof, including the INT_MIN / -1 and % -1 exclusions. -/
def binary (op : XLang.Core.Op) (x y : Int) : Except Signal Value :=
  match op with
  | .lt => .ok (.bool (x < y))
  | .le => .ok (.bool (x ≤ y))
  | .ge => .ok (.bool (x ≥ y))
  | .gt => .ok (.bool (x > y))
  | _ =>
    match XLang.GenC.cStep op x y with
    | some z => .ok (.int z)
    | none => .error (.undefined "undefined int32 arithmetic")

private def invoke (code : Code) (ev : Eval) (id : Id) (args : List Value) : Exec Value := do
  let some fn := code.functions.find? (·.name == id) | throw (.unsupported "unknown function")
  unless args.length == fn.params.length do throw (.undefined "wrong arity")
  scope [] do
    for (name, ty) in fn.params, v in args do
      checkType ty v
      declare name v
    let v ← try
      let v ← ev fn.body
      if fn.result == .unit then pure Value.unit
      else if code.implicitResult then pure v
      else throw (.undefined "missing return")
    catch
      | .returned v => pure v
      | .brk | .cont => throw (.undefined "loop control outside loop")
      | signal => throw signal
    checkType fn.result v
    return v

/-- Executable big-step semantics. Fuel bounds expression depth, loop
    iterations and nested calls. Operands are evaluated left to right. -/
def eval (code : Code) : Nat → Eval
  | 0, _ => throw .exhausted
  | fuel+1, e => do
    let ev := eval code fuel
    match e with
    | .unit => return .unit
    | .bool b => return .bool b
    | .int i => return .int (← expectInt (.int i))
    | .var _ | .index .. | .deref _ => load (← address ev e)
    | .ref lhs => return .ptr (← address ev lhs)
    | .block xs =>
      scope (← get).locals do
        let mut v := Value.unit
        for x in xs do v ← ev x
        return v
    | .decl x t init =>
      if t == .other then throw (.unsupported "declaration type")
      let v ← match init with
        | none => pure Value.uninitialized
        | some rhs => do
          let v ← ev rhs
          checkType t v
          pure v
      declare x v
      return .unit
    | .assign lhs rhs =>
      let a ← address ev lhs
      store a (← ev rhs)
      return .unit
    | .array n xs =>
      unless n == xs.length do throw (.unsupported "partial array initializer")
      buffer (← xs.mapM ev)
    | .length arr =>
      let .buffer _ n ← ev arr | throw (.undefined "expected buffer")
      return .int (← expectInt (.int n))
    | .record fs xs =>
      unless fs.length == xs.length do throw (.undefined "struct initializer arity")
      return .record (fs.zip (← xs.mapM ev))
    | .field obj name =>
      let .record fields ← ev obj | throw (.unsupported "field access on non-record")
      let some v := fields.lookup name | throw (.undefined "missing field")
      return v
    | .bin op l r =>
      let x ← expectInt (← ev l)
      let y ← expectInt (← ev r)
      match binary op x y with
      | .ok v => return v
      | .error s => throw s
    | .equal l r =>
      let x ← ev l
      let y ← ev r
      match x, y with
      | .int a, .int b => return .bool (a == b)
      | .bool a, .bool b => return .bool (a == b)
      | .ptr a, .ptr b => return .bool (a == b)
      | _, _ => throw (.unsupported "equality")
    | .neg a => return .bool (!(← expectBool (← ev a)))
    | .and l r =>
      if ← expectBool (← ev l) then return .bool (← expectBool (← ev r))
      return .bool false
    | .or l r =>
      if ← expectBool (← ev l) then return .bool true
      return .bool (← expectBool (← ev r))
    | .ite c y n => if ← expectBool (← ev c) then ev y else ev n
    | .loop c b =>
      unless ← expectBool (← ev c) do return .unit
      try discard (ev b)
      catch
        | .brk => return .unit
        | .cont => pure ()
        | s => throw s
      ev e
    | .brk => throw .brk
    | .cont => throw .cont
    | .ret a => throw (.returned (← ev a))
    | .check c =>
      unless ← expectBool (← ev c) do throw .assertion
      return .unit
    | .call id args => invoke code ev id (← args.mapM ev)
    | .unsupported why => throw (.unsupported why)

def execute (code : Code) (fuel : Nat) (fn : String) (args : List Value) (initial : Store := {}) :
    Except Signal Value × Store :=
  (invoke code (eval code fuel) (identifier fn) args).run initial

end GenC
