/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Read
import XLang.Proofs.Simplify
import Stainless.Semantics

/-!
The executable first-order fragment and its embedding into the final tree
semantics agree at every call depth, including stuck and out-of-fuel runs.
No oracle operation is needed by this fragment.
-/

namespace XLang.Core.Agreement
open Stainless

def value : Value → Semantics.Value
  | .int i => .IntV i
  | .bool b => .BoolV b

def result (f : α → β) : Result α → Semantics.Result β
  | .stuck => .Stuck
  | .outOfFuel => .OutOfFuel
  | .ok x => .Ok (f x)

def opExpr (op : Op) : Semantics.Expr → Semantics.Expr → Semantics.Expr :=
  match op with
  | .add => .Plus
  | .sub => .Minus
  | .mul => .Times
  | .div => .JVMDivision
  | .rem => .JVMRemainder
  | .lt => .LessThan
  | .gt => .GreaterThan
  | .le => .LessEquals
  | .ge => .GreaterEquals

mutual
def expr : Expr → Semantics.Expr
  | .lit (.int x) => .IntegerLiteral x
  | .lit (.bool b) => .BooleanLiteral b
  | .var x => .Variable x
  | .letE x e b => .Let x (expr e) (expr b)
  | .ite c a b => .IfExpr (expr c) (expr a) (expr b)
  | .bin op a b => opExpr op (expr a) (expr b)
  | .require c b => .Require (expr c) (expr b)
  | .ensuring b x p => .Ensuring (expr b) x (expr p)
  | .call f args => .FunctionInvocation f [] (exprs args)
def exprs : List Expr → List Semantics.Expr
  | [] => []
  | e :: es => expr e :: exprs es
end

/-- The fragment is untyped, and evaluation doesn't read the types of a function: they are all
`Unit`. -/
def funDef (f : Fun) : Semantics.FunDef :=
  .FunDef f.id [] f.params (f.params.map fun _ => .UnitType) .UnitType (expr f.body)
def program (fs : List Fun) : Semantics.Program :=
  .Program (fs.map funDef) [] [] [] .NoFunctionEquality .TotalFunctions
def bindings (env : Env) := env.map fun (x, v) => Semantics.Binding.Binding x (value v)
def environment (env : Env) : Semantics.Env := .Env [] (bindings env)

theorem lookup_eq (env : Env) (x : String) :
    Semantics.lookup_var (bindings env) x = result value (lookup x env) := by
  induction env with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨y, v⟩ := pair
    simp only [bindings, List.map_cons, Semantics.lookup_var, lookup]
    split
    · rfl
    · exact ih

theorem find_eq (fs : List Fun) (x : String) :
    Semantics.lookup_fun (fs.map funDef) x = result funDef (find x fs) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, funDef, Semantics.lookup_fun, find]
    split
    · rfl
    · exact ih

theorem bind_eq (xs : List String) (vs : List Value) :
    Semantics.bind_all xs (vs.map value) = result bindings (bind xs vs) := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      rw [List.map_cons, Semantics.bind_all, ih, bind]
      cases bind xs vs <;> rfl

variable (O : Semantics.Oracle) (P : Semantics.Program) (n : Nat) {g : Bool}

set_option maxHeartbeats 3000000 in
theorem op_eq (env : Env) (op : Op) (a b : Semantics.Expr) (va vb : Result Value)
    (ha : Semantics.eval O P g n (environment env) a = result value va)
    (hb : Semantics.eval O P g n (environment env) b = result value vb) :
    Semantics.eval O P g n (environment env) (opExpr op a b) =
      result value (va.next fun x => vb.next fun y => binary op x y) := by
  cases op <;> simp only [opExpr] <;> rw [Semantics.eval, ha, hb]
  all_goals
    cases va with
    | stuck | outOfFuel => rfl
    | ok x =>
      cases vb with
      | stuck | outOfFuel => rfl
      | ok y =>
        cases x <;> cases y <;> first
          | rfl
          | rename_i z
            by_cases hz : z = 0 <;>
              simp_all [result, value, Result.next, binary, Semantics.zero_divisor,
                        Semantics.trem, Semantics.tdiv, quotient, Semantics.arith_div, Semantics.arith_rem]

theorem env_bind_eq (env : Env) (x : String) (v : Value) :
    Semantics.env_bind (environment env) x (value v) = environment ((x,v) :: env) := rfl

variable (dispatch : Dispatch)
  (hc : ∀ id vs, Semantics.call O P g n id [] [] (vs.map value) = result value (dispatch id vs))
include hc

-- args_eq uses the dispatch hypothesis through the mutual call to eval_eq.
set_option linter.unusedSectionVars false in
mutual
theorem eval_eq (e : Expr) (env : Env) :
    Semantics.eval O P g n (environment env) (expr e) = result value (eval dispatch env e) := by
  cases e with
  | lit v => cases v <;> rw [expr, Semantics.eval, eval] <;> rfl
  | var x =>
    rw [expr, Semantics.eval, eval]
    exact lookup_eq env x
  | bin op a b =>
    rw [expr, eval]
    exact op_eq O P n env op _ _ _ _ (eval_eq a env) (eval_eq b env)
  | letE x a b =>
    rw [expr, Semantics.eval, eval, eval_eq a env]
    cases eval dispatch env a with
    | ok v => exact eval_eq b ((x,v) :: env)
    | _ => rfl
  | ite c a b =>
    rw [expr, Semantics.eval, Semantics.eval_bool, eval, eval_eq c env]
    cases eval dispatch env c with
    | ok v =>
      cases v with
      | int _ => rfl
      | bool test =>
        cases test
        · exact eval_eq b env
        · exact eval_eq a env
    | _ => rfl
  | require c b =>
    rw [expr, Semantics.eval, Semantics.eval_bool, eval, eval_eq c env]
    cases eval dispatch env c with
    | ok v =>
      cases v with
      | int _ => rfl
      | bool test =>
        cases test
        · rfl
        · exact eval_eq b env
    | _ => rfl
  | ensuring b x p =>
    rw [expr, Semantics.eval, eval, eval_eq b env]
    cases eval dispatch env b with
    | ok v =>
      simp only [result, Result.next, Semantics.eval_bool]
      rw [env_bind_eq, eval_eq p ((x,v) :: env)]
      cases eval dispatch ((x,v) :: env) p with
      | ok u => cases u with
        | int _ => rfl
        | bool test => cases test <;> rfl
      | _ => rfl
    | _ => rfl
  | call id args =>
    rw [expr, Semantics.eval, eval, args_eq args env]
    cases evalArgs dispatch env args with
    | ok vs => exact hc id vs
    | _ => rfl

theorem args_eq (es : List Expr) (env : Env) :
    Semantics.eval_list O P g n (environment env) (exprs es) =
      result (List.map value) (evalArgs dispatch env es) := by
  cases es with
  | nil => rw [exprs, Semantics.eval_list, evalArgs]; rfl
  | cons e rest =>
    rw [exprs, Semantics.eval_list, evalArgs, eval_eq e env, args_eq rest env]
    cases eval dispatch env e <;> cases evalArgs dispatch env rest <;> rfl
end

omit hc in
theorem run_eq (fs : List Fun) (id : String) (vs : List Value) :
    Semantics.call O (program fs) g n id [] [] (vs.map value) =
      result value (run fs n id vs) := by
  induction n generalizing id vs with
  | zero => rw [Semantics.call, run]; rfl
  | succ n ih =>
    rw [Semantics.call, run]
    have pos : ¬ ((↑(n+1) : Int) ≤ 0) := by omega
    rw [dite_eq_right pos]
    simp only [program, find_eq]
    cases find id fs with
    | ok f =>
      simp only [result, funDef, bind_eq, Result.next]
      cases bind f.params vs with
      | ok env =>
        have sub : (↑(n+1) : Int) - 1 = n := by omega
        rw [sub]
        exact eval_eq O (program fs) n (run fs n) ih f.body env
      | _ => rfl
    | _ => rfl

omit hc in
/-- Successful linking fixes the reachable fragment used by both runs.
No assumptions about the accuracy of the Scala extraction pipeline enter here. -/
theorem execute_eq (p : Program) (name : String) (args : List Value)
    (fs : List Fun) (entry : String) (h : link p name = .ok (fs, entry)) :
    (execute p name args n).map (result value) =
    .ok (Semantics.call O (program fs) g n entry [] [] (args.map value)) := by
  rw [execute, h, run_eq]
  rfl

omit hc in
theorem simplified_call (fs : List Fun) (id : String) (vs : List Value) :
    Semantics.call O (program (fs.map simplifyFun)) g n id [] [] (vs.map value) =
    Semantics.call O (program fs) g n id [] [] (vs.map value) := by
  rw [run_eq, run_eq, run_simplified]

omit hc in
theorem append_eq (a b : Env) :
    Semantics.append_env (bindings a) (bindings b) = bindings (a ++ b) := by
  induction a with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨id, v⟩ := pair
    simp only [bindings, List.map_cons, List.cons_append, Semantics.append_env]
    exact congrArg (List.cons _) ih

omit hc in
theorem closure_eq (fs : List Fun) (params : List Semantics.Param)
    (body : Expr) (captured : Env) (vs : List Value) :
    Semantics.apply O (program fs) g n
      (.ClosureV params (expr body) (environment captured)) (vs.map value) =
    result value ((Closure.mk (Semantics.param_ids params) body captured).apply fs vs n) := by
  cases n with
  | zero => rw [environment, Semantics.apply, Closure.apply]; rfl
  | succ n =>
    rw [environment, Semantics.apply, Closure.apply]
    have pos : ¬ ((↑(n+1) : Int) ≤ 0) := by omega
    have sub : (↑(n+1) : Int) - 1 = n := by omega
    rw [dite_eq_right pos, bind_eq, sub]
    cases bind (Semantics.param_ids params) vs with
    | ok bs =>
      simp only [result, Result.next, append_eq]
      exact eval_eq O (program fs) n (run fs n) (run_eq O n fs) body (bs ++ captured)
    | _ => rfl

end XLang.Core.Agreement
