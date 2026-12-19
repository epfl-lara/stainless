/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.Syntax
import GenC.TailRec.Audit

/-! Read both snapshots into the same control language. Parameter positions and
    fresh scratch slots have no source-level names in that language. Check their
    declarations, types, freshness and every use before erasing the names. -/
namespace GenC.TailRec.Control
open XLang (SExpr)

private def name? : SExpr → Option String
  | .list [.atom "ValDef", .atom name, _, _] => some name
  | _ => none

private def binding (v : SExpr) : SExpr := .list [.atom "Binding", v]

private def distinct (xs : List String) :=
  (xs.map XLang.metadata).eraseDups.length == xs.length

private def collect (decls : Bool) : Nat → SExpr → List SExpr
  | 0, _ => []
  | d+1, x =>
    match x with
    | .atom a => if !decls && a.startsWith "\"" then [x] else []
    | .list xs =>
      let rest := xs.flatMap (collect decls d)
      match xs with
      | .atom "Decl" :: vd :: _ => if decls then vd :: rest else rest
      | _ => rest

private structure Scope where
  name : String
  ctx : List SExpr
  params : List SExpr
  regs : List SExpr
  locals : List SExpr
  reserved : List (List UInt16)
  fuel : Nat
  flag : Option SExpr

private def fresh (s : Scope) (id : String) : Bool :=
  (XLang.metadata id).any fun key => !s.reserved.contains key

private def available (s : Scope) (id : String) : Bool :=
  let key := XLang.metadata id
  fresh s id && !(s.regs ++ s.flag.toList).any (fun v => (name? v >>= XLang.metadata) == key)

private def slot (s : Scope) (mutable : Bool) (p v : SExpr) : Option String := do
  let .list [_, _, ty, _] := p | none
  let .list [.atom "ValDef", .atom id, ty', .atom mode] := v | none
  guard (ty == ty' && mode == toString mutable && fresh s id)
  return id

/-- Alpha-normalize only Binding nodes, never field names or class data.
    Reject hidden control flow, source parameters left in the loop, and
    references to scratch identifiers in ordinary expressions. -/
private def norm (s : Scope) : Nat → SExpr → Option SExpr
  | 0, _ => none
  | d+1, x => do
    match x with
    | .list [.atom "Binding", v] =>
      if let some (_,p) := (s.regs.zip s.params).find? (fun (r,_) => r == v) then
        return binding p
      let id ← name? v
      guard (!fresh s id && !(s.params.any fun p => name? p == some id))
      return x
    | .list [.atom "FunVal", .atom f] =>
      guard (f != s.name)
      return x
    | .list xs =>
      if let some (.atom tag) := xs.head? then
        guard (!["Decl", "Block", "If", "IfElse", "While", "Goto", "Continue",
          "Break", "Return", "Labeled"].contains tag)
        if tag == "Assign" || tag == "Ref" then
          if let some (SExpr.list [.atom "Binding", v]) := xs[1]? then
            guard (!s.regs.contains v && !s.ctx.contains v)
      return .list (← xs.mapM (norm s d))
    | .atom _ => return x

private def unitLit : SExpr := .list [.atom "Lit", .list [.atom "UnitLit"]]
private def retUnit : SExpr := .list [.atom "Return", unitLit]
private def falseLit : SExpr := .list [.atom "Lit", .list [.atom "BoolLit", .atom "false"]]
private def boolType : SExpr := .list [.atom "PrimitiveType", .list [.atom "BoolType"]]
private def trueLit : SExpr := .list [.atom "Lit", .list [.atom "BoolLit", .atom "true"]]

private def term (s : Scope) (x : SExpr) : Option Term := do
  if x == unitLit then return .unit
  if let .list [.atom "Binding", v] := x then
    if s.locals.contains v then return .localVar v.render
  return .expr (← norm s s.fuel x).render

private def rhs (s : Scope) (x : SExpr) : Option Rhs := do
  if let .list [.atom "App", .list [.atom "FunVal", .atom f], .list extra, .list args] := x then
    if f == s.name then
      guard (extra == s.ctx.map binding && args.length == s.params.length)
      return .self (← args.mapM (term s))
  return .term (← term s x)

/-- Represent a test and its complement with one expression and a polarity.
    Only integral comparisons, equality and boolean negation have such pairs. -/
private def condition (s : Scope) : Nat → SExpr → Option (Term × Bool)
  | 0, _ => none
  | d+1, x => do
    match x with
    | .list [.atom "UnOp", .list [.atom "Not"], e] =>
      let (q,b) ← condition s d e
      return (q, !b)
    | .list [.atom "BinOp", .list [.atom op], a, b] =>
      let pos := match op with
        | "NotEquals" => "Equals"
        | "GreaterThan" => "LessEquals"
        | "LessThan" => "GreaterEquals"
        | _ => op
      return (← term s (.list [.atom "BinOp", .list [.atom pos], a, b]), pos == op)
    | _ => return (← term s x, true)

private def stmts : SExpr → List SExpr
  | .list [.atom "Block", .list xs] => xs
  | x => [x]

/-- Read the actual staging instructions as a run of saves and indexed
    copies. Do not use the SIR arguments to recover the saved expressions. -/
private def staging (s : Scope) (xs : List SExpr) : Option (List Term × List SExpr) := do
  let n := s.params.length
  guard (n > 0 && xs.length ≥ 2*n)
  let pairs ← (s.params.zip (xs.take n)).mapM fun (p, x) => do
    let .list [.atom "Decl", v, .list [arg]] := x | none
    let id ← slot s false p v
    guard (available s id)
    return (id, v, ← term s arg)
  guard (distinct (pairs.map Prod.fst))
  let writes := (s.regs.zip pairs).map fun (r, _, v, _) =>
    SExpr.list [.atom "Assign", binding r, binding v]
  guard (writes == (xs.drop n).take n)
  return (pairs.map (·.2.2), xs.drop (2*n))

private def code (s : Scope) : Nat → List SExpr → Option Code
  | _, [] => some .stop
  | 0, _ => none
  | d+1, x :: rest => do
    let read := code s d
    match x with
    | .list [.atom "Block", .list xs] => read (xs ++ rest)
    | .list [.atom "Return", val] => return .ret (← rhs s val) (← read rest)
    | .list [.atom "Decl", v, .list init] =>
      if s.locals.contains v then
        return .decl v.render (← init.head?.mapM (rhs s)) (← read rest)
      -- A fresh flag scoped to this one inner loop. It starts false, can
      -- only be set just before breaking, and is tested immediately on exit.
      if let .list [.atom "While", test, body] :: .list [.atom "If", use, jump] :: tail := rest then
        let .list [_, .atom id, ty, .atom "true"] := v | none
        guard (available s id && ty == boolType && init == [falseLit] && use == binding v &&
          jump == .list [.atom "Continue"] && s.flag.isNone)
        let inner ← code { s with flag := some v } d (stmts body)
        return .loop (← term s test) inner (← read tail)
      let (args, tail) ← staging s (x :: rest)
      return saves args (copies 0 args.length (← read tail))
    | .list [.atom "IfElse", test, a, b] =>
      let (q,pos) ← condition s s.fuel test
      let yes ← read (stmts a)
      let no ← read (stmts b)
      return .branch q (select pos yes no) (select pos no yes) (← read rest)
    | .list [.atom "If", test, a] =>
      let (q,pos) ← condition s s.fuel test
      let yes ← read (stmts a)
      return .branch q (select pos yes .stop) (select pos .stop yes) (← read rest)
    | .list [.atom "While", test, body] =>
      return .loop (← term s test) (← code { s with flag := none } d (stmts body)) (← read rest)
    | .list [.atom "Assign", lhs, val] =>
      if let some flag := s.flag then
        if lhs == binding flag then
          let .list [.atom "Break"] :: tail := rest | none
          guard (val == trueLit)
          return .jump .marked (← read tail)
      return .act (← rhs s x) (← read rest)
    | .list [.atom "Break"] => return .jump .brk (← read rest)
    | .list [.atom "Continue"] => return .jump .cont (← read rest)
    | .list [.atom "Goto", .atom l] => return .jump (.gotoLabel l) (← read rest)
    | _ =>
      if x == unitLit then read rest
      else return .act (← rhs s x) (← read rest)


private def prologue (s : Scope) (xs : List SExpr) : Option (Scope × List SExpr) := do
  guard (xs.length > s.params.length)
  let regs ← (s.params.zip xs).mapM fun (p, x) => do
    let .list [.atom "Decl", v, .list [init]] := x | none
    guard (init == binding p)
    let id ← slot s true p v
    return (id, v)
  guard (distinct (regs.map Prod.fst))
  return ({ s with regs := regs.map Prod.snd }, xs.drop s.params.length)

private def forever (s : Scope) (unit : Bool) (label : Option String) (x : SExpr) :
    Option Target := do
  let .list [.atom "While", test, body] := x | none
  guard (test == trueLit)
  let xs := stmts body
  if unit then guard (xs.getLast? == some retUnit)
  return .forever label (← code s s.fuel (if unit then xs.dropLast else xs))

private def loopTarget (s : Scope) (unit : Bool) (x : SExpr) (implicitRet : Bool) :
    Option Target := do
  let (s, xs) ← prologue s (stmts x)
  if let [.list [.atom "Labeled", .atom l, loop]] := xs then
    guard (fresh s l)
    return ← forever s unit (some l) loop
  let .list [.atom "While", test, body] :: rest := xs | none
  if test == trueLit && rest.isEmpty then return ← forever s unit none (.list [.atom "While", test, body])
  let (q,pos) ← condition s s.fuel test
  guard (unit || !rest.isEmpty)
  -- Falling out of a void function and a final return () are equivalent.
  let base := if rest.isEmpty && implicitRet then [retUnit] else rest
  return .guarded ⟨q, pos, ← code s s.fuel (stmts body), ← code s s.fuel base⟩

private def functionPair (reserved : List (List UInt16)) (a b : SExpr) : Except String Pair := do
  let .list [.atom "FunDef", .atom name, ty, .list ctx, .list ps,
      .list [.atom "FunBodyAST", old], ex, pureFlag] := a | throw "expected SIR function"
  let .list [_, _, _, _, _, .list [.atom "FunBodyAST", new], _, _] := b
    | throw s!"expected TIR body for {name}"
  let expected := SExpr.list [.atom "FunDef", .atom name, ty, .list ctx, .list ps,
    .list [.atom "FunBodyAST", new], ex, pureFlag]
  unless b == expected do throw s!"signature changed for {name}"
  let unit := ty == .list [.atom "PrimitiveType", .list [.atom "UnitType"]]
  let fuel := old.render.length + new.render.length
  let locals := collect true old.depth old
  unless distinct ((ctx ++ ps ++ locals).filterMap name?) do throw s!"ambiguous bindings in {name}"
  let s : Scope := ⟨name, ctx, ps, ps, locals, reserved, fuel, none⟩
  let some src := code s fuel (stmts old) | throw s!"unsupported SIR in {name}"
  let candidates := [loopTarget s unit new false, loopTarget s unit new true,
    (code s fuel (stmts new)).map Target.plain]
  for dst in candidates.filterMap id do
    let p := Pair.mk name ps.length unit src dst
    if audit p then return p
  throw s!"invalid or unsupported TIR in {name}"

/-- Match by function identifier. All unchanged definitions, globals and
    classes must agree. No failed projection of a changed body is skipped. -/
def projectChanges (before after : String) : Except String (List Pair) := do
  let a ← GenC.read before
  let b ← GenC.read after
  let .list [_, _, _, .list [_, globals, .list fs, classes]] := a.tree | throw "expected SIR"
  let .list [_, _, _, .list [_, globals', .list gs, classes']] := b.tree | throw "expected TIR"
  unless a.stage == .structInlining && b.stage == .tailRecElim do throw "expected SIR then TIR"
  unless globals == globals' && classes == classes' do throw "globals or classes changed"
  let reserved := (collect false a.tree.depth a.tree).filterMap (fun x => x.atom? >>= XLang.metadata)
  -- TailRecTransformer indexes definitions by name. Identical repeated
  -- instantiations are coalesced. Conflicting definitions still fail.
  let fs := fs.eraseDups
  let names := fs.filterMap fun f => f.items[1]? >>= SExpr.atom?
  unless distinct names && fs.length == gs.length do throw "ambiguous or changed function set"
  let mut out := []
  for f in fs do
    let some g := gs.find? (fun g => g.items[1]? == f.items[1]?) | throw "missing TIR function"
    if f != g then out := (← functionPair reserved f g) :: out
  return out.reverse

def checkChanges (before after : String) : Except String (List Pair) :=
  match projectChanges before after with
  | .error e => .error e
  | .ok ps => if ps.all audit then .ok ps else .error "unverified rewrite"

/-- CLI guarantee for every changed function, relative to the same
    interpretation of the unchanged expression language on both sides. -/
theorem checkChanges_sound {before after : String} {ps : List Pair} {p : Pair}
    {V W : Type} {op : Ops V W} {depth : Nat} {args : List V} {w out : W} {v : V}
    (ok : checkChanges before after = .ok ps) (mem : p ∈ ps)
    (h : Invoke op p.source p.unit p.arity depth args w v out) :
    p.target.runs op p.unit p.arity args w v out := by
  unfold checkChanges at ok
  split at ok
  · contradiction
  · split at ok
    · cases ok
      exact audit_sound (List.all_eq_true.mp (by assumption) p mem) h
    · contradiction

end GenC.TailRec.Control
