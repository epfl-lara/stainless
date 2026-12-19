/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Values

namespace XLang.Runtime
open SExpr

def allocate (v : Value) : Exec Nat := do
  let heap ← get
  set (heap.push v)
  return heap.size

def load (i : Nat) : Exec Value := do
  let some v := (← get)[i]? | throw (.stuck "dangling reference")
  return v

def arrayData : Value → Exec (List Value)
  | .ref i => do
    let .array xs ← load i | throw (.stuck "expected array")
    return xs
  | _ => throw (.stuck "expected array reference")

def store (addr : Nat) (v : Value) : Exec Unit := do
  let heap ← get
  if h : addr < heap.size then set (heap.set addr v)
  else throw (.stuck "dangling reference")

def updateArray (ref : Value) (idx : Nat) (v : Value) : Exec Unit := do
  let .ref addr := ref | throw (.stuck "expected an array")
  let xs ← arrayData ref
  let _ ← atIndex xs idx
  store addr (.array (xs.set idx v))

def captureReturn (action : Exec Value) : Exec (Value × Bool) := do
  try return (← action, false)
  catch
    | .returned v => return (v, true)
    | signal => throw signal

def boundary (action : Exec Value) : Exec Value := do
  return (← captureReturn action).1

/-- Snapshots of flat arrays get a new identity. Refuse an unsupported deep
copy rather than retaining a pointer into the current state. -/
def snapshot (heap : Heap) (v : Value) : Exec Value := do
  if keyable v then return v
  if let .ref addr := v then
    if let some (.array xs) := heap[addr]? then
      if xs.all keyable then return .ref (← allocate (.array xs))
  throw (.unsupported "snapshot of nested mutable data")

def effectTags : List String :=
  ["let-var", "assign", "block", "array-update", "swap", "while", "return",
   "old", "snapshot", "fresh-copy", "reads", "modifies", "large-array"]

def effects (before : Heap) (ev : Eval) (env : Env) (e : SExpr)
    (tag : String) (args : List SExpr) : Exec Value := do
  let sub := ev env
  match tag, args with
  | "let-var", [vd, init, body] =>
    let addr ← allocate (← sub init)
    ev ((← checked (binder vd), .cell addr) :: env) body
  | "assign", [target, rhs] =>
    let ("var", .atom id :: _) := target.view | throw (.stuck "assignment target")
    let some (.cell addr) := env.lookup id | throw (.stuck "immutable binding")
    store addr (← sub rhs)
    return .unit
  | "block", [.list statements, last] =>
    for statement in statements do let _ ← sub statement
    sub last
  | "array-update", [a, i, x] =>
    updateArray (← sub a) (← index (← sub i)) (← sub x)
    return .unit
  | "swap", [a, i, b, j] =>
    let x ← sub a
    let m ← index (← sub i)
    let y ← sub b
    let n ← index (← sub j)
    let left ← atIndex (← arrayData x) m
    let right ← atIndex (← arrayData y) n
    updateArray x m right
    updateArray y n left
    return .unit
  | "while", [c, body, .list inv, .list normal, _] =>
    for pred in inv ++ normal do
      unless ← expectBool (← sub pred) do throw (.stuck "loop invariant")
    if ← expectBool (← sub c) then
      let _ ← sub body
      sub e
    else return .unit
  | "return", [v] => throw (.returned (← sub v))
  | "old", [x] =>
    match (sub x).run before with
    | (.ok v, heap) => snapshot heap v
    | (.error s, _) => throw s
  | "snapshot", [x] | "fresh-copy", [x] =>
    let v ← sub x
    snapshot (← get) v
  | "reads", [_, body] | "modifies", [_, body] => sub body
  | "large-array", [.list entries, d, size] =>
    let pairs ← entries.mapM fun pair => do
      let .list [.atom k, x] := pair | throw (.stuck "invalid array entry")
      return (k.toInt?.getD 0, ← sub x)
    let defaultValue ← sub d
    let len ← index (← sub size)
    if len > 1000000 then throw .exhausted
    let xs := (List.range len).map fun i => (pairs.lookup (Int.ofNat i)).getD defaultValue
    return .ref (← allocate (.array xs))
  | _, _ => throw (.unsupported tag)

end XLang.Runtime
