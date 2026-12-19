/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Proofs.GenC

namespace GenC

/-- Identifiers are compared by decoded JVM code units, independent of escaping. -/
abbrev Id := List UInt16

def identifier (name : String) : Id :=
  name.toList.flatMap fun c =>
    if c.toNat < 65536 then [c.toNat.toUInt16]
    else
      let n := c.toNat - 65536
      [(55296 + n / 1024).toUInt16, (56320 + n % 1024).toUInt16]

inductive Ty where
  | i32 | bool | unit | array | pointer | record | other
  deriving BEq, Repr

/-- The common executable fragment of GenC IR and CAST. -/
inductive Expr where
  | int (i : Int)
  | bool (b : Bool)
  | unit
  | var (x : Id)
  | block (xs : List Expr)
  | decl (x : Id) (ty : Ty) (init : Option Expr)
  | assign (lhs rhs : Expr)
  | ref (lhs : Expr)
  | deref (p : Expr)
  | array (length : Nat) (xs : List Expr)
  | index (a i : Expr)
  | length (a : Expr)
  | record (fields : List Id) (values : List Expr)
  | field (obj : Expr) (name : Id)
  | bin (op : XLang.Core.Op) (l r : Expr)
  | equal (l r : Expr)
  | neg (arg : Expr)
  | and (l r : Expr)
  | or (l r : Expr)
  | ite (cond yes no : Expr)
  | loop (cond body : Expr)
  | labeled (label : Id) (body : Expr)
  | gotoLabel (label : Id)
  | brk | cont
  | check (cond : Expr)
  | ret (e : Expr)
  | call (fn : Id) (args : List Expr)
  | unsupported (reason : String)
  deriving Repr

structure FunctionDef where
  name : Id
  params : List (Id × Ty)
  result : Ty
  body : Expr
  deriving Repr

structure Code where
  functions : List FunctionDef
  /-- Initial Scala2IR functions may have an implicit result. -/
  implicitResult : Bool
  deriving Repr

end GenC
