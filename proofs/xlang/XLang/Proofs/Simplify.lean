/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Core

/-!
Verified versions of literal folding and the identity-let rule of
Inox's ExprOps.simplifyArithmetic and SymbolOps.simplifyLets.
Failure-producing expressions such as division by zero stay in the tree.
-/

namespace XLang.Core

def foldBin (op : Op) (a b : Expr) : Expr :=
  match a, b with
  | .lit x, .lit y =>
    match binary op x y with
    | .ok z => .lit z
    | _ => .bin op a b
  | _, _ => .bin op a b

def foldLet (id : String) (e b : Expr) : Expr :=
  match b with
  | .var y => if id = y then e else .letE id e b
  | _ => .letE id e b

mutual
def simplify : Expr → Expr
  | .bin op a b => foldBin op (simplify a) (simplify b)
  | .letE x a b => foldLet x (simplify a) (simplify b)
  | .ite c a b => .ite (simplify c) (simplify a) (simplify b)
  | .require c a => .require (simplify c) (simplify a)
  | .ensuring b x p => .ensuring (simplify b) x (simplify p)
  | .call f args => .call f (simplifyArgs args)
  | .lit v => .lit v
  | .var x => .var x
def simplifyArgs : List Expr → List Expr
  | [] => []
  | e :: es => simplify e :: simplifyArgs es
end

def simplifyFun (f : Fun) := { f with body := simplify f.body }

variable (d : Dispatch) (env : Env)

theorem foldBin_eq (op : Op) (a b : Expr) :
    eval d env (foldBin op a b) = eval d env (.bin op a b) := by
  unfold foldBin
  split
  · split
    · rename_i x y z h
      simp [eval, Result.next, h]
    · rfl
  · rfl

theorem foldLet_eq (id : String) (a b : Expr) :
    eval d env (foldLet id a b) = eval d env (.letE id a b) := by
  unfold foldLet
  split
  · split
    · subst_vars
      rw [eval]
      cases eval d env a <;> simp [Result.next, eval, lookup]
    · rfl
  · rfl

mutual
theorem simplify_eq (e : Expr) (scope : Env) :
    eval d scope (simplify e) = eval d scope e := by
  cases e with
  | lit _ | var _ => rw [simplify]
  | bin op a b => rw [simplify, foldBin_eq, eval, eval, simplify_eq a scope]
                  simp only [simplify_eq b scope]
  | letE x a b =>
    rw [simplify, foldLet_eq, eval, eval, simplify_eq a scope]
    simp only [simplify_eq b]
  | ite c a b =>
    rw [simplify, eval, eval, simplify_eq c scope]
    simp only [simplify_eq a, simplify_eq b]
  | require c a =>
    rw [simplify, eval, eval, simplify_eq c scope]
    simp only [simplify_eq a]
  | ensuring b x p =>
    rw [simplify, eval, eval, simplify_eq b scope]
    simp only [simplify_eq p]
  | call id es => rw [simplify, eval, eval, simplifyArgs_eq es scope]

theorem simplifyArgs_eq (es : List Expr) (scope : Env) :
    evalArgs d scope (simplifyArgs es) = evalArgs d scope es := by
  cases es with
  | nil => rw [simplifyArgs]
  | cons e es =>
    rw [simplifyArgs, evalArgs, evalArgs, simplify_eq e scope]
    simp only [simplifyArgs_eq es]
end

theorem find_simplified (fs : List Fun) (id : String) :
    find id (fs.map simplifyFun) = (find id fs).next (fun f => .ok (simplifyFun f)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, find, find, ih]
    by_cases h : id = f.id <;> simp [simplifyFun, h, Result.next]

/-- Simultaneously optimize all functions, including mutually recursive calls. -/
theorem run_simplified (fs : List Fun) (n : Nat) :
    run (fs.map simplifyFun) n = run fs n := by
  induction n with
  | zero => funext id vs; rw [run, run]
  | succ n ih =>
    funext id vs
    rw [run, run, find_simplified, ih]
    cases find id fs with
    | ok f =>
      cases h : bind f.params vs <;> simp [Result.next, simplifyFun, h, simplify_eq]
    | _ => rfl

end XLang.Core
