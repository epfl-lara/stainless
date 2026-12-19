/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.Semantics

namespace GenC.TailRec

variable {α β : Type}

theorem run_bind (a : Exec α) (f : α → Exec β) (s : Store) :
    (a >>= f).run s = match a.run s with
      | (.ok x, t) => (f x).run t
      | (.error e, t) => (.error e, t) := by
  change (match a.run s with | (r,t) => (ExceptT.bindCont f r) t) = _
  cases a.run s with
  | mk r t => cases r <;> rfl

theorem run_pure (v : α) (s : Store) :
    (pure v : Exec α).run s = (.ok v, s) := rfl

theorem run_throw (e : Signal) (s : Store) :
    (throw e : Exec α).run s = (.error e, s) := rfl

theorem run_get (s : Store) : (get : Exec Store).run s = (.ok s, s) := rfl

theorem run_catch (a : Exec α) (f : Signal → Exec α) (s : Store) :
    (tryCatch a f).run s = match a.run s with
      | (.ok x, t) => (.ok x, t)
      | (.error e, t) => (f e).run t := by
  simp only [tryCatch, tryCatchThe, MonadExceptOf.tryCatch, ExceptT.tryCatch, ExceptT.run, ExceptT.mk, bind, StateT.bind]
  cases a s with
  | mk r t => cases r <;> rfl

theorem run_scope (env : Env) (a : Exec Value) (s : Store) :
    (scope env a).run s =
    let r := a.run { s with locals := env }
    (r.1, { r.2 with locals := s.locals }) := rfl

def extend (s : Store) (x : Id) (v : Value) : Store :=
  ⟨(x, s.memory.size) :: s.locals, s.memory.push v⟩

theorem run_declare (s : Store) (x : Id) (v : Value) :
    (declare x v).run s = (.ok (), extend s x v) := rfl

theorem run_return (c : Code) (n : Nat) (e : Expr) (s t : Store) (v : Value)
    (h : (eval c n e).run s = (.ok v,t)) :
    (eval c (n+1) (.ret e)).run s = (.error (.returned v),t) := by
  simp only [eval, run_bind, h, run_throw]

theorem run_branch (c : Code) (n : Nat) (test a b : Expr) (s : Store) (q : Bool)
    (h : (eval c n test).run s = (.ok (.bool q),s)) :
    (eval c (n+1) (.ite test a b)).run s = (eval c n (if q then a else b)).run s := by
  cases q <;> simp [eval, run_bind, h, expectBool]

theorem run_block (c : Code) (n : Nat) (xs : List Expr) (s t : Store) (r : Except Signal Value)
    (h : (statements (eval c n) xs).run s = (r,t)) :
    (eval c (n+1) (.block xs)).run s = (r,{t with locals := s.locals}) := by
  simp only [eval, run_bind, run_get, run_scope, h]


structure Fits (t : Ty) (v : Value) : Prop where
  known : t ≠ .other
  init : v ≠ .uninitialized
  ok : ∀ s, (checkType t v).run s = (.ok (),s)

theorem run_decl (c : Code) (n : Nat) (e : Expr) (s : Store) (v : Value) (x : Id) (t : Ty)
    (hv : Fits t v) (h : (eval c n e).run s = (.ok v,s)) :
    (eval c (n+1) (.decl x t (some e))).run s = (.ok .unit, extend s x v) := by
  have hn : (t == .other) = false := by cases t <;> first | rfl | exact (hv.known rfl).elim
  simp only [eval, hn, Bool.false_eq_true, ↓reduceIte, run_bind, h, hv.ok, run_declare, run_pure]

theorem run_seq (ev : Eval) (e hd : Expr) (xs : List Expr) (s t : Store)
    (h : (ev e).run s = (.ok .unit,t)) :
    (statements ev (e :: hd :: xs)).run s = (statements ev (hd :: xs)).run t := by
  simp only [statements, run_bind, h]

theorem run_done (c : Code) (n : Nat) (body : Expr) (s t : Store) (v : Value)
    (h : (eval c (n+1) body).run s = (.error (.returned v),t)) :
    (eval c (n+2) (.loop (.bool true) body)).run s = (.error (.returned v),t) := by
  rw [eval]
  have b : (eval c (n+1) (.bool true)).run s = (.ok (.bool true),s) := by rw [eval]; rfl
  simp only [run_bind, b, expectBool, run_pure, run_catch, h, run_throw, ↓reduceIte]

theorem run_again (c : Code) (n : Nat) (body : Expr) (s t : Store)
    (h : (eval c (n+1) body).run s = (.error .cont,t)) :
    (eval c (n+2) (.loop (.bool true) body)).run s =
      (eval c (n+1) (.loop (.bool true) body)).run t := by
  rw [eval]
  have b : (eval c (n+1) (.bool true)).run s = (.ok (.bool true),s) := by rw [eval]; rfl
  simp only [run_bind, b, expectBool, run_pure, run_catch, h, ↓reduceIte]
  rfl

theorem run_invoke {c : Code} {n : Nat} {f : FunctionDef} {vs : List Value}
    {s t u : Store} {v : Value}
    (found : c.functions.find? (·.name == f.name) = some f)
    (arity : vs.length = f.params.length)
    (args : (bindParams f.params vs).run {s with locals := []} = (.ok (),t))
    (body : (eval c n f.body).run t = (.error (.returned v),u))
    (ok : Fits f.result v) :
    (invoke c (eval c n) f.name vs).run s = (.ok v, { u with locals := s.locals }) := by
  simp only [invoke, found, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
    args, run_catch, body, run_pure, ok.ok]

end GenC.TailRec
