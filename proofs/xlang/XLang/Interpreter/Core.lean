/- Copyright 2009-2026 EPFL, Lausanne -/
import Std

namespace XLang.Core

inductive Value where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, BEq

inductive Op where
  | add | sub | mul | div | rem | lt | le | gt | ge
  deriving Repr, BEq

inductive Expr where
  | lit (v : Value)
  | var (id : String)
  | letE (id : String) (value body : Expr)
  | ite (cond yes no : Expr)
  | bin (op : Op) (left right : Expr)
  | require (cond body : Expr)
  | ensuring (body : Expr) (result : String) (post : Expr)
  | call (id : String) (args : List Expr)
  deriving Repr, BEq

structure Fun where
  id : String
  params : List String
  body : Expr
  deriving Repr, BEq

inductive Result (α : Type) where
  | ok (v : α)
  | stuck
  | outOfFuel
  deriving Repr, BEq

def Result.next (r : Result α) (f : α → Result β) : Result β :=
  match r with
  | .ok x => f x
  | .stuck => .stuck
  | .outOfFuel => .outOfFuel

abbrev Env := List (String × Value)
abbrev Dispatch := String → List Value → Result Value

def lookup (id : String) : Env → Result Value
  | [] => .stuck
  | (x,v) :: xs => if id = x then .ok v else lookup id xs

def bind : List String → List Value → Result Env
  | [], [] => .ok []
  | x :: xs, v :: vs => (bind xs vs).next fun tail => .ok ((x,v) :: tail)
  | _, _ => .stuck

def find (id : String) : List Fun → Result Fun
  | [] => .stuck
  | f :: fs => if id = f.id then .ok f else find id fs

def quotient (x y : Int) : Int := if 0 ≤ x then x / y else 0 - ((0 - x) / y)

def binary (op : Op) (a b : Value) : Result Value :=
  match a, b with
  | .int x, .int y =>
    match op with
    | .add => .ok (.int (x + y))
    | .sub => .ok (.int (x - y))
    | .mul => .ok (.int (x * y))
    | .div => if y = 0 then .stuck else .ok (.int (quotient x y))
    | .rem => if y = 0 then .stuck else .ok (.int (x - y * quotient x y))
    | .lt => .ok (.bool (decide (x < y)))
    | .ge => .ok (.bool (!decide (x < y)))
    | .gt => .ok (.bool (decide (y < x)))
    | .le => .ok (.bool (!decide (y < x)))
  | _, _ => .stuck

def truth : Value → Result Bool
  | .bool b => .ok b
  | _ => .stuck

mutual
def eval (dispatch : Dispatch) (env : Env) : Expr → Result Value
  | .lit v => .ok v
  | .var x => lookup x env
  | .letE x e body => (eval dispatch env e).next fun v => eval dispatch ((x,v) :: env) body
  | .ite c a b => ((eval dispatch env c).next truth).next fun test =>
    if test then eval dispatch env a else eval dispatch env b
  | .require c body => ((eval dispatch env c).next truth).next fun test =>
    if test then eval dispatch env body else .stuck
  | .ensuring body x post => (eval dispatch env body).next fun v =>
    ((eval dispatch ((x,v) :: env) post).next truth).next fun test =>
      if test then .ok v else .stuck
  | .bin op a b => (eval dispatch env a).next fun left =>
    (eval dispatch env b).next fun right => binary op left right
  | .call id args => (evalArgs dispatch env args).next (dispatch id)

def evalArgs (dispatch : Dispatch) (env : Env) : List Expr → Result (List Value)
  | [] => .ok []
  | e :: es => (eval dispatch env e).next fun v =>
    (evalArgs dispatch env es).next fun vs => .ok (v :: vs)
end

/-- Fuel bounds call depth. Sibling expressions use the same budget. -/
def run (fs : List Fun) : Nat → Dispatch
  | 0, _, _ => .outOfFuel
  | n+1, id, args =>
    (find id fs).next fun f =>
      (bind f.params args).next fun env => eval (run fs n) env f.body

/-- A lambda whose arguments and free variables are scalar. Apply with
the defining environment, giving the new parameters precedence. -/
structure Closure where
  params : List String
  body : Expr
  captured : Env

def Closure.apply (f : Closure) (fs : List Fun) (vs : List Value) : Nat → Result Value
  | 0 => .outOfFuel
  | n+1 => (bind f.params vs).next fun bs => eval (run fs n) (bs ++ f.captured) f.body

end XLang.Core
