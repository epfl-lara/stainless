/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Syntax.Program
import XLang.Interpreter.Core

namespace XLang
open SExpr

def SExpr.view : SExpr → String × List SExpr
  | .list (.atom tag :: args) => (tag, fieldsOnly args)
  | _ => ("", [])

def binder (x : SExpr) : Except String String := do
  let ("val", .atom id :: _) := x.view | throw "expected a value definition"
  return id

structure Decl where
  id : String
  params : List String
  paramTypes : List SExpr
  resultType : SExpr
  body : SExpr
  flags : List SExpr
  deriving Repr

def declaration (d : SExpr) : Except String Decl := do
  let (_, [.atom id, _, .list ps, ret, body, .list flags]) := d.view | throw "invalid function"
  let types ← ps.mapM fun param => do
    let ("val", [_, t, _]) := param.view | throw "expected a typed parameter"
    return t
  return ⟨id, ← ps.mapM binder, types, ret, body, flags⟩

def Program.definitions (p : Program) (i : Nat) : List SExpr :=
  (p.tree.items.drop 6).flatMap fun u => (u.items[i]?.map items).getD []

def Program.functions (p : Program) : Except String (List Decl) :=
  (p.definitions 4).mapM declaration

def Program.identifiers (p : Program) : List SExpr :=
  ((p.tree.items[5]?.map items).getD []).drop 1

def Program.resolve (p : Program) (fs : List Decl) (name : String) : Except String String := do
  if fs.any (·.id == name) then return name
  let wanted := metadata ("\"" ++ name.replace "\"" "\"\"" ++ "\"")
  let ids := p.identifiers.filterMap fun row =>
    match row.items with
    | .atom id :: .atom s :: _ =>
      if metadata s == wanted && fs.any (·.id == id) then some id else none
    | _ => none
  match ids with
  | [id] => return id
  | [] => throw s!"no function named {name}"
  | _ => throw s!"ambiguous function {name}, use its identifier"

namespace Core

def scalarType (t : SExpr) : Bool := t.view.1 == "Int" || t.view.1 == "Bool"

def operator : String → Option Op
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "jvm-div" => some .div
  | "jvm-rem" => some .rem
  | "<" => some .lt
  | ">" => some .gt
  | "<=" => some .le
  | ">=" => some .ge
  | _ => none

def project : Nat → SExpr → Except String Expr
  | 0, _ => .error "missing expression"
  | d+1, x => do
    let sub := project d
    match x.view with
    | ("int", [.atom s]) =>
      let some n := s.toInt? | throw "invalid integer"
      return .lit (.int n)
    | ("bool", [.atom b]) => return .lit (.bool (b == "true"))
    | ("var", [.atom id, tp, _]) =>
      unless scalarType tp do throw s!"unsupported variable type {tp.view.1}"
      return .var id
    | ("let", [v, a, b]) => return .letE (← binder v) (← sub a) (← sub b)
    | ("ite", [c, a, b]) => return .ite (← sub c) (← sub a) (← sub b)
    | ("neg", [a]) => return .bin .sub (.lit (.int 0)) (← sub a)
    | ("not", [a]) => return .ite (← sub a) (.lit (.bool false)) (.lit (.bool true))
    | ("and", [.list xs]) =>
      return (← xs.mapM sub).foldr (fun x acc => .ite x acc (.lit (.bool false))) (.lit (.bool true))
    | ("or", [.list xs]) =>
      return (← xs.mapM sub).foldr (fun x acc => .ite x (.lit (.bool true)) acc) (.lit (.bool false))
    | ("=>", [a,b]) => return .ite (← sub a) (← sub b) (.lit (.bool true))
    | ("assume", [c, b]) | ("require", [c, b]) | ("assert", [c, _, b]) =>
      return .require (← sub c) (← sub b)
    | ("!", [b, _]) | ("decreases", [_, b]) => sub b
    | ("ensuring", [b, lam]) =>
      let ("lambda", [.list [v], post]) := lam.view | throw "expected a unary postcondition"
      return .ensuring (← sub b) (← binder v) (← sub post)
    | ("call", [.atom id, .list [], .list args]) => return .call id (← args.mapM sub)
    | (op, [a, b]) =>
      let some f := operator op | throw s!"unsupported expression {op}"
      return .bin f (← sub a) (← sub b)
    | (tag, _) => throw s!"unsupported expression {tag}"

mutual
def calls : Expr → List String
  | .lit _ | .var _ => []
  | .call id xs => id :: callsAll xs
  | .bin _ x y | .require x y | .ensuring x _ y | .letE _ x y => calls x ++ calls y
  | .ite c x y => calls c ++ calls x ++ calls y
def callsAll : List Expr → List String
  | [] => []
  | x :: xs => calls x ++ callsAll xs
end

/-- Only the reachable functions must belong to the executable fragment.
Visit each identifier at most once, even for mutually recursive functions. -/
def prepare (fs : List Decl) (entry : String) : Except String (List Fun) := do
  let mut todo : Keys := ({} : Keys).insert entry
  let mut done : Keys := {}
  let mut result := []
  for _ in [:fs.length] do
    if todo.isEmpty then break
    let wave := todo
    for f in fs do
      if wave.contains f.id then
        if f.flags.any (fun flag => flag.view.1 == "extern") then
          throw s!"missing interpretation for {f.id}"
        unless scalarType f.resultType && f.paramTypes.all scalarType do
          throw s!"unsupported signature for {f.id}, expected only BigInt or Boolean"
        let e ← project f.body.depth f.body
        result := ⟨f.id, f.params, e⟩ :: result
        done := done.insert f.id
        todo := todo.erase f.id
        for g in calls e do
          unless done.contains g do todo := todo.insert g
  unless todo.isEmpty do throw s!"unknown functions {todo.toList}"
  return result.reverse

def link (p : Program) (name : String) : Except String (List Fun × String) := do
  let fs ← p.functions
  let entry ← p.resolve fs name
  return (← prepare fs entry, entry)

def execute (p : Program) (name : String) (args : List Value) (fuel : Nat) :
    Except String (Result Value) := do
  let (fs, entry) ← link p name
  return run fs fuel entry args

end Core
end XLang
