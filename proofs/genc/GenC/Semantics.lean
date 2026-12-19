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
  | gotoLabel (label : Id)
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

def expectInt : Value → Exec Int
  | .int i => if XLang.GenC.fits i then pure i else throw (.undefined "out of int32 range")
  | _ => throw (.undefined "expected int32")

def expectBool : Value → Exec Bool
  | .bool b => pure b
  | _ => throw (.undefined "expected bool")

def checkType (t : Ty) (v : Value) : Exec Unit := do
  match t, v with
  | .other, _ => throw (.unsupported "type")
  | .i32, _ => discard (expectInt v)
  | .bool, .bool _ | .unit, .unit | .record, .record _
  | .array, .buffer .. | .pointer, .ptr _ | .pointer, .buffer .. => pure ()
  | _, _ => throw (.undefined "type mismatch")

def declare (x : Id) (v : Value) : Exec Unit := do
  let a ← allocate v
  modify fun s => { s with locals := (x, a) :: s.locals }

/-- Scope exit removes bindings but preserves changes through shared addresses,
    including when control leaves via break, continue or return. -/
def scope (env : Env) (action : Exec Value) : Exec Value := ExceptT.mk fun s =>
  let r := action.run { s with locals := env }
  (r.1, { r.2 with locals := s.locals })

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

/-- Explicit list recursions expose the left-to-right order to the simulation proof. -/
def bindParams : List (Id × Ty) → List Value → Exec Unit
  | [], [] => pure ()
  | (name, ty) :: ps, v :: vs => do
    checkType ty v
    declare name v
    bindParams ps vs
  | _, _ => throw (.undefined "wrong arity")

def statements (ev : Eval) : List Expr → Exec Value
  | [] => pure .unit
  | [e] => ev e
  | e :: next :: es => do
    let _ ← ev e
    statements ev (next :: es)

def arguments (ev : Eval) : List Expr → Exec (List Value)
  | [] => pure []
  | e :: es => do
    let v ← ev e
    return v :: (← arguments ev es)

def equalValue : Value → Value → Option Bool
  | .int a, .int b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .ptr a, .ptr b => some (a == b)
  | _, _ => none

def invoke (code : Code) (ev : Eval) (id : Id) (args : List Value) : Exec Value := do
  let some fn := code.functions.find? (·.name == id) | throw (.unsupported "unknown function")
  unless args.length == fn.params.length do throw (.undefined "wrong arity")
  scope [] do
    bindParams fn.params args
    let v ← try
      let v ← ev fn.body
      if fn.result == .unit then pure Value.unit
      else if code.implicitResult then pure v
      else throw (.undefined "missing return")
    catch
      | .returned v => pure v
      | .brk | .cont => throw (.undefined "loop control outside loop")
      | .gotoLabel _ => throw (.undefined "unbound label")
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
      scope (← get).locals (statements ev xs)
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
      let some b := equalValue x y | throw (.unsupported "equality")
      return .bool b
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
      try
        let _ ← ev b
        pure ()
      catch
        | .brk => return .unit
        | .cont => pure ()
        | s => throw s
      ev e
    -- GenC only generates backwards jumps to enclosing labels. Each
    -- intervening scope unwinds before execution restarts at the label.
    | .labeled label body =>
      try ev body catch
        | .gotoLabel dest => if dest == label then ev e else throw (.gotoLabel dest)
        | s => throw s
    | .gotoLabel label => throw (.gotoLabel label)
    | .brk => throw .brk
    | .cont => throw .cont
    | .ret a => throw (.returned (← ev a))
    | .check c =>
      unless ← expectBool (← ev c) do throw .assertion
      return .unit
    | .call id args => invoke code ev id (← arguments ev args)
    | .unsupported why => throw (.unsupported why)

def execute (code : Code) (fuel : Nat) (fn : String) (args : List Value) (initial : Store := {}) :
    Except Signal Value × Store :=
  (invoke code (eval code fuel) (identifier fn) args).run initial

end GenC
