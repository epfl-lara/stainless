/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Read

/-!
A first part of imperative elimination. Each local has a distinct location
named by its identifier. Assignment overwrites that location. Lowering uses
immutable bindings that shadow old versions. Functions are first-order, so
no closure can read a local after the block returns.
-/

namespace XLang.Core

def SameLocals (a b : Env) := ∀ x, lookup x a = lookup x b

theorem SameLocals.extend {a b : Env} (h : SameLocals a b) (x : String) (v : Value) :
    SameLocals ((x,v) :: a) ((x,v) :: b) := by
  intro y
  simp [lookup, h y]

def overwrite (x : String) (v : Value) : Env → Env
  | [] => [(x,v)]
  | (y,w) :: rest => if x = y then (y,v) :: rest else (y,w) :: overwrite x v rest

theorem overwrite_eq (x : String) (v : Value) (a : Env) :
    SameLocals (overwrite x v a) ((x,v) :: a) := by
  intro key
  induction a with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨y,w⟩ := head
    by_cases h : x = y
    · subst x
      by_cases eq : key = y <;> simp [overwrite, lookup, eq]
    · by_cases hx : key = x
      · subst key
        simp [overwrite, lookup, h] at ih ⊢
        exact ih
      · simp [overwrite, lookup, h, hx] at ih ⊢
        rw [ih]

variable (d : Dispatch)

mutual
theorem same_eval (e : Expr) {a b : Env} (h : SameLocals a b) :
    eval d a e = eval d b e := by
  cases e with
  | lit _ => rw [eval, eval]
  | var x => rw [eval, eval, h x]
  | bin op x y => rw [eval, eval, same_eval x h]; simp only [same_eval y h]
  | letE x v body =>
    rw [eval, eval, same_eval v h]
    simp only [fun w => same_eval body (h.extend x w)]
  | ite c x y => rw [eval, eval, same_eval c h]; simp only [same_eval x h, same_eval y h]
  | require c x => rw [eval, eval, same_eval c h]; simp only [same_eval x h]
  | ensuring body x post =>
    rw [eval, eval, same_eval body h]
    simp only [fun w => same_eval post (h.extend x w)]
  | call id es => rw [eval, eval, same_args es h]

theorem same_args (es : List Expr) {a b : Env} (h : SameLocals a b) :
    evalArgs d a es = evalArgs d b es := by
  cases es with
  | nil => rfl
  | cons e es => rw [evalArgs, evalArgs, same_eval e h]; simp only [same_args es h]
end

inductive Block where
  | finish (e : Expr)
  | assign (x : String) (rhs : Expr) (rest : Block)
  | branch (cond : Expr) (yes no : Block)
  deriving Repr

def Block.run (env : Env) : Block → Result Value
  | .finish e => eval d env e
  | .assign x e rest => (eval d env e).next fun v => Block.run (overwrite x v env) rest
  | .branch c x y => ((eval d env c).next truth).next fun test =>
      if test then Block.run env x else Block.run env y

def Block.lower : Block → Expr
  | .finish e => e
  | .assign x e rest => .letE x e rest.lower
  | .branch c x y => .ite c x.lower y.lower

theorem Block.lower_correct (b : Block) (env : Env) :
    b.run d env = eval d env b.lower := by
  induction b generalizing env with
  | finish => rfl
  | branch c x y hx hy => simp only [run, lower, eval, hx, hy]
  | assign x e rest ih =>
    rw [run, lower, eval]
    cases eval d env e with
    | ok v => exact (ih _).trans (same_eval d rest.lower (overwrite_eq x v env))
    | _ => rfl

/-- Read a tail block with local declarations, statement assignments and a
conditional or a core expression at the end. The source supplies fresh ids. -/
def Block.project : Nat → SExpr → Except String Block
  | 0, _ => .error "missing block"
  | n+1, e => do
    match e.view with
    | ("let-var", [vd, rhs, body]) | ("let", [vd, rhs, body]) =>
      return .assign (← binder vd) (← Core.project n rhs) (← Block.project n body)
    | ("ite", [c,x,y]) =>
      return .branch (← Core.project n c) (← Block.project n x) (← Block.project n y)
    | ("block", [.list stmts, last]) =>
      let mut b ← Block.project n last
      for stmt in stmts.reverse do
        let ("assign", [v,rhs]) := stmt.view | throw "expected assignment"
        let ("var", .atom x :: _) := v.view | throw "expected variable"
        b := .assign x (← Core.project n rhs) b
      return b
    | _ => return .finish (← Core.project (n+1) e)

end XLang.Core
