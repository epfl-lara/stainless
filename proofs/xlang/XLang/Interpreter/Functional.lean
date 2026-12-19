/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Objects

namespace XLang.Runtime
open SExpr

def literal (x : SExpr) : Exec Value := do
  match x.view with
  | ("unit-literal", []) => return .unit
  | ("int", [.atom s]) => return .int (s.toInt?.getD 0)
  | ("bool", [.atom s]) => return .bool (s == "true")
  | ("char", [.atom s]) => return .char (s.toNat?.getD 0)
  | ("string", [.list cs]) =>
    return .str (cs.map fun c => (c.atom?.bind String.toInt?).getD 0)
  | ("bv", [.atom s, .atom n, .atom width]) =>
    let w := width.toNat?.getD 0
    if w > 65536 then throw (.unsupported "bit-vector width")
    return bitvector (s == "true") w (bits n)
  | (tag, _) => throw (.unsupported tag)

def extend (env : Env) (ids : List String) (args : List Value) : Exec Env := do
  unless ids.length == args.length do throw (.stuck "wrong function arity")
  return ids.zip args ++ env

def bindPattern (b : SExpr) (v : Value) (env : Env) : Exec (Option Env) := do
  match b with
  | .list [] => return some env
  | .list [vd] => return some ((← checked (binder vd), v) :: env)
  | _ => throw (.stuck "invalid binder")

def matchPat (ctx : Context) : Nat → SExpr → Value → Env → Exec (Option Env)
  | 0, _, _, _ => throw .exhausted
  | n+1, pat, v, env => do
    let (tag, b :: args) := pat.view | throw (.unsupported "empty pattern")
    match tag, args with
    | "wildcard-pattern", [] => bindPattern b v env
    | "literal-pattern", [l] =>
      if ← equal v (← literal l) then bindPattern b v env else return none
    | "alternative-pattern", [.list ps] =>
      for p in ps do
        if (← matchPat ctx n p v env).isSome then return ← bindPattern b v env
      return none
    | "instance-of-pattern", [tp] =>
      if ← instanceOf ctx v tp then bindPattern b v env else return none
    | "class-pattern", [tp, .list ps] =>
      let (id, vs) ← object v
      unless id == (← checked (classId tp)) && ps.length == vs.length do return none
      let mut scope := env
      for p in ps, field in vs do
        let some next ← matchPat ctx n p field scope | return none
        scope := next
      bindPattern b v scope
    | "tuple-pattern", [.list _] | "adt-pattern", [_, _, .list _] =>
      let some (ps, vs) := (match v, args with
        | .tuple vs, [.list ps] => some (ps,vs)
        | .data k vs, [.atom id, _, .list ps] => if k == id then some (ps,vs) else none
        | _, _ => none) | return none
      if ps.length != vs.length then return none
      let mut scope := env
      for p in ps, field in vs do
        let some next ← matchPat ctx n p field scope | return none
        scope := next
      bindPattern b v scope
    | _, _ => throw (.unsupported tag)

def casesOf (ctx : Context) (ev : Eval) (env : Env) (v : Value) (cases : List SExpr)
    (failure : Signal) : Exec Value := do
  for arm in cases do
    let ("match-case", [p, .list guardExpr, rhs]) := arm.view | throw (.stuck "invalid case")
    if let some scope ← matchPat ctx p.depth p v env then
      if let [g] := guardExpr then
        unless ← expectBool (← ev scope g) do continue
      return ← ev scope rhs
  throw failure

def invoke (ctx : Context) (ev : Eval) (id : String) (args : List Value)
    (outer : Env := []) : Exec Value := do
  let some f := ctx.functions.find? (·.id == id) | throw (.unsupported s!"unknown function {id}")
  if f.flags.any (fun flag => flag.view.1 == "extern") then throw (.unsupported s!"external {id}")
  boundary (ev (← extend outer f.params args) f.body)

def applyClosure (ev : Eval) (fn : Value) (args : List Value) : Exec Value := do
  let .closure params body captured := fn | throw (.stuck "expected a closure")
  ev (← extend captured params args) body

def collection (ev : SExpr → Exec Value) (tag : String) (args : List SExpr) : Exec Value := do
  match tag, args with
  | "tuple", [.list es] => return .tuple (← es.mapM ev)
  | "tuple-select", [e, .atom n] =>
    let .tuple vs ← ev e | throw (.stuck "expected tuple")
    let some (i+1) := n.toNat? | throw (.stuck "bad tuple index")
    atIndex vs i
  | "adt", [.atom id, _, .list args] => return .data id (← args.mapM ev)
  | "is-constructor", [e, .atom id] =>
    let .data k _ ← ev e | throw (.stuck "expected datatype")
    return .bool (k == id)
  | "finite-set", [.list es, _] => return .set (← es.mapM fun e => do key (← ev e))
  | "finite-bag", [.list ps, _] =>
    let pairs ← pairValues ev ps
    let entries ← pairs.mapM fun (k,v) => do pure (k, max 0 (← number v))
    return .bag entries.reverse
  | "finite-map", [.list ps, d, _, _] =>
    let pairs ← pairValues ev ps
    return .map pairs.reverse (← ev d)
  | "map-updated", [m, k, v] =>
    let .map entries d ← ev m | throw (.stuck "expected map")
    return .map (((← key (← ev k)), ← ev v) :: entries) d
  | "map-merge", [mask, a, b] =>
    let .set ks ← ev mask | throw (.stuck "expected mask")
    let .map xs d ← ev a | throw (.stuck "expected map")
    let .map ys e ← ev b | throw (.stuck "expected map")
    return .map ((ks.map fun k => (k, select xs d k)) ++ ys) e
  | "finite-array", [.list es, _] => return .ref (← allocate (.array (← es.mapM ev)))
  | "array-select", [a, i] =>
    let ref ← ev a
    let idx ← index (← ev i)
    atIndex (← arrayData ref) idx
  | "array-length", [a] => return int32 (← arrayData (← ev a)).length
  | "array-updated", [a, i, e] =>
    let ref ← ev a
    let idx ← index (← ev i)
    let v ← ev e
    let vs ← arrayData ref
    let _ ← atIndex vs idx
    return .ref (← allocate (.array (vs.set idx v)))
  | _, [a,b] =>
    if let some op := Core.operator tag then arithmetic op (← ev a) (← ev b)
    else if ["element-of-set", "set-add", "subset-of", "set-union", "set-intersection",
        "set-difference", "bag-add", "multiplicity-in-bag", "bag-union", "bag-intersection",
        "bag-difference", "map-apply"].contains tag then
      collectionOp tag (← ev a) (← ev b)
    else throw (.unsupported tag)
  | _, _ => throw (.unsupported tag)

def recursiveScope (defs : List SExpr) (env : Env) : Exec Env := do
  let entries ← checked (defs.mapM declaration)
  return (entries.map fun f => (f.id, Value.recGroup defs env)) ++ env

def eval (ctx : Context) : Nat → Eval
  | 0, _, _ => throw .exhausted
  | n+1, env, e => do
    let recurse := eval ctx n
    let sub := recurse env
    match e.view with
    | ("unit-literal", _) | ("int", _) | ("char", _) | ("string", _) | ("bv", _) | ("bool", _) => literal e
    | ("var", .atom x :: _) =>
      let some v := env.lookup x | throw (.stuck s!"unbound variable {x}")
      match v with
      | .cell i => load i
      | _ => return v
    | ("let", [vd, a, b]) => recurse ((← checked (binder vd), ← sub a) :: env) b
    | ("ite", [c, a, b]) => if ← expectBool (← sub c) then sub a else sub b
    | ("and", [.list xs]) =>
      for x in xs do unless ← expectBool (← sub x) do return .bool false
      return .bool true
    | ("or", [.list xs]) =>
      for x in xs do if ← expectBool (← sub x) then return .bool true
      return .bool false
    | ("=>", [a,b]) => if ← expectBool (← sub a) then sub b else return .bool true
    | ("not", [a]) => return .bool (!(← expectBool (← sub a)))
    | ("neg", [a]) =>
      let v ← sub a
      let z := match v with | .bv s w _ => Value.bv s w 0 | _ => Value.int 0
      arithmetic .sub z v
    | ("=", [a,b]) => return .bool (← equal (← sub a) (← sub b))
    | ("call", [.atom id, _, .list args]) =>
      let vs ← args.mapM sub
      invoke ctx (eval { ctx with before := ← get } n) id vs
    | ("let-rec", [.list defs, body]) => recurse (← recursiveScope defs env) body
    | ("apply-let-rec", [.atom id, _, _, _, .list args]) =>
      let some (.recGroup defs captured) := env.lookup id | throw (.stuck "unbound local function")
      let locals ← checked (defs.mapM declaration)
      let vs ← args.mapM sub
      let entry := { ctx with functions := locals ++ ctx.functions, before := ← get }
      invoke entry (eval entry n) id vs (← recursiveScope defs captured)
    | ("let-class", [.list defs, body]) =>
      eval (← checked (ctx.extendClasses defs env)) n env body
    | ("class-constructor", [tp, .list es]) | ("local-class-constructor", [tp, .list es]) =>
      makeObject ctx tp (← es.mapM sub)
    | ("class-selector", [obj, .atom id]) | ("local-class-selector", [obj, .atom id, _]) =>
      fieldAccess ctx (← sub obj) id none
    | ("field-assign", [obj, .atom id, rhs]) =>
      fieldAccess ctx (← sub obj) id (some (← sub rhs))
    | ("this", _) | ("local-this", _) =>
      let some v := env.lookup "" | throw (.stuck "unbound receiver")
      return v
    | ("method-call", [receiver, .atom method, _, .list es]) =>
      let v ← sub receiver
      let args ← es.mapM sub
      let (target, scope) ← dispatch ctx v method
      invoke ctx (eval { ctx with before := ← get } n) target args scope
    | ("local-method-invocation", [receiver, method, _, _, .list es]) =>
      let ("var", .atom id :: _) := method.view | throw (.stuck "expected method variable")
      let v ← sub receiver
      let args ← es.mapM sub
      let (target, scope) ← dispatch ctx v id
      invoke ctx (eval { ctx with before := ← get } n) target args scope
    | ("is-instance-of", [x, tp]) => return .bool (← instanceOf ctx (← sub x) tp)
    | ("as-instance-of", [x, tp]) =>
      let v ← sub x
      unless ← instanceOf ctx v tp do throw (.stuck "failed cast")
      return v
    | ("throw", [x]) => throw (.thrown (← sub x))
    | ("throwing", [body, pred]) =>
      try sub body
      catch
        | .thrown v =>
          unless ← expectBool (← applyClosure recurse (← sub pred) [v]) do
            throw (.stuck "exception postcondition")
          throw (.thrown v)
        | signal => throw signal
    | ("try", [body, .list arms, .list last]) =>
      let action : Exec Value := do
        try sub body
        catch
          | .thrown v => casesOf ctx recurse env v arms (.thrown v)
          | signal => throw signal
      finalize action (do for x in last do let _ ← sub x)
    | ("lambda", [.list ps, body]) => return .closure (← checked (ps.mapM binder)) body env
    | ("apply", [fn, .list args]) => applyClosure recurse (← sub fn) (← args.mapM sub)
    | ("match", [x, .list arms]) => casesOf ctx recurse env (← sub x) arms (.stuck "match failure")
    | ("require", [c,b]) | ("assume", [c,b]) | ("assert", [c,_,b]) =>
      unless ← expectBool (← sub c) do throw (.stuck "contract")
      sub b
    | ("ensuring", [b,post]) =>
      let (v, early) ← captureReturn (sub b)
      unless ← expectBool (← applyClosure recurse (← sub post) [v]) do throw (.stuck "postcondition")
      if early then throw (.returned v)
      return v
    | ("!", [b,_]) | ("decreases", [_,b]) => sub b
    | ("error", _) => throw (.stuck "error")
    | (tag, args) =>
      if effectTags.contains tag then effects ctx.before recurse env e tag args
      else collection sub tag args

def execute (p : Program) (name : String) (args : List Value) (fuel : Nat) :
    Except String (Except Signal Value × Heap) := do
  let context ← Context.create p
  let entry ← p.resolve context.functions name
  let action : Exec Value := do
    let vs ← args.mapM fun v => do
      match v with
      | .array _ => return Value.ref (← allocate v)
      | _ => return v
    let ctx := { context with before := ← get }
    invoke ctx (eval ctx fuel) entry vs
  return action.run #[]

end XLang.Runtime
