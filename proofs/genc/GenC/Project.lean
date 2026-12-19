/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.Language
import GenC.Syntax

namespace GenC
open XLang (SExpr metadata)

private def ty : SExpr → Ty
  | .list [_, .list [.atom "Int32Type"]] => .i32
  | .list [_, .list [.atom "BoolType"]] => .bool
  | .list [_, .list [.atom "UnitType"]] => .unit
  | .list (.atom "ArrayType" :: _) => .array
  | .list [.atom "Pointer", _] | .list [.atom "ReferenceType", _] => .pointer
  | .list (.atom "Struct" :: _) => .record
  | _ => .other

-- These projections run on checked syntax, so names have already passed isMetadata.
private def name (s : String) : Id := (metadata s).getD []

private def varDef : SExpr → Id × Ty
  | .list (_ :: .atom s :: t :: _) => (name s, ty t)
  | _ => ([], .other)

private def binary (op : String) (l r : Expr) : Expr :=
  match op with
  | "Plus" => .bin .add l r
  | "Minus" => .bin .sub l r
  | "Times" => .bin .mul l r
  | "Div" => .bin .div l r
  | "Modulo" => .bin .rem l r
  | "LessThan" => .bin .lt l r
  | "LessEquals" => .bin .le l r
  | "GreaterThan" => .bin .gt l r
  | "GreaterEquals" => .bin .ge l r
  | "Equals" => .equal l r
  | "NotEquals" => .neg (.equal l r)
  | "And" => .and l r
  | "Or" => .or l r
  | _ => .unsupported op

private def array (n : String) (xs : List Expr) : Expr :=
  match n.toNat? with
  | some len => .array len xs
  | none => .unsupported "negative array size"

private def expr : Nat → SExpr → Expr
  | 0, _ => .unsupported "missing expression"
  | d+1, e =>
    let sub := expr d
    match e with
    | .list [.atom "Lit", .list [.atom "Int32Lit", .atom i]] => .int (i.toInt?.getD 0)
    | .list [.atom "Lit", .list [.atom "BoolLit", .atom b]] => .bool (b == "true")
    | .list [.atom "Lit", .list [.atom "UnitLit"]] => .unit
    | .list [.atom "Binding", .atom s] => .var (name s)
    | .list [.atom "Binding", v] => .var (varDef v).1
    | .list [.atom "Block", .list xs] => .block (xs.map sub)
    | .list [.atom "Decl", v, .list init] =>
      let (x, t) := varDef v
      .decl x t (init.head?.map sub)
    | .list [.atom "Decl", .atom s, t, .list init] => .decl (name s) (ty t) (init.head?.map sub)
    | .list [.atom "Assign", l, r] => .assign (sub l) (sub r)
    | .list [.atom "Ref", a] => .ref (sub a)
    | .list [.atom "Deref", a] => .deref (sub a)
    | .list [.atom "ArrayInit", .list [.atom "ArrayAllocStatic", _, .atom n,
        .list [.atom "Right", .list xs]]] => array n (xs.map sub)
    | .list [.atom "DeclArrayStatic", .atom s, _, .atom n, .list xs] =>
      .decl (name s) .array (some (array n (xs.map sub)))
    | .list [.atom "ArrayAccess", a, i] => .index (sub a) (sub i)
    | .list [.atom "ArrayLength", a] => .length (sub a)
    | .list [.atom "StructInit", .list [_, _, .list fs, _, _], .list xs] =>
      let ids := fs.filterMap fun
        | .list [v, _] => some (varDef v).1
        | _ => none
      .record ids (xs.map sub)
    | .list [.atom "FieldAccess", a, .atom s] => .field (sub a) (name s)
    | .list [.atom "BinOp", .list [.atom op], l, r] => binary op (sub l) (sub r)
    | .list [.atom "UnOp", .list [.atom "Not"], a] => .neg (sub a)
    | .list [.atom "UnOp", .list [.atom "UMinus"], a] => .bin .sub (.int 0) (sub a)
    | .list [.atom "If", c, y] => .ite (sub c) (sub y) .unit
    | .list [.atom "IfElse", c, y, n] => .ite (sub c) (sub y) (sub n)
    | .list [.atom "While", c, b] => .loop (sub c) (sub b)
    | .list [.atom "Labeled", .atom l, body] => .labeled (name l) (sub body)
    | .list [.atom "Goto", .atom l] => .gotoLabel (name l)
    | .list [.atom "Break"] => .brk
    | .list [.atom "Continue"] => .cont
    | .list [.atom "Return", a] => .ret (sub a)
    | .list [.atom "Assert", a] => .check (sub a)
    | .list [.atom "App", .list [.atom "FunVal", .atom f], .list ctx, .list args] =>
      .call (name f) ((ctx ++ args).map sub)
    | .list [.atom "Call", .list [.atom "Binding", .atom f], .list args] =>
      .call (name f) (args.map sub)
    | .list (.atom tag :: _) => .unsupported tag
    | _ => .unsupported "invalid expression"

private def functionDef (f : SExpr) : Except String FunctionDef := do
  let (id, result, params, body) ← match f with
    | .list [.atom "FunDef", .atom id, r, .list ctx, .list ps, b, _, _] => pure (id, r, ctx ++ ps, b)
    | .list [.atom "Fun", .atom id, r, .list ps, b, _, _] => pure (id, r, ps, b)
    | _ => throw "expected a function"
  let body := match body with
    | .list [.atom "FunBodyAST", b] | .list [.atom "Left", b] => expr b.depth b
    | _ => .unsupported "manual or dropped function"
  return ⟨name id, params.map varDef, ty result, body⟩

/-- Unreachable foreign bodies do not prevent running closed functions. -/
def project (p : Program) : Except String Code := do
  let .list [_, _, _, root] := p.tree | throw "missing program"
  let (globals, fns) ← match root with
    | .list [_, .list ds, .list fs, _] | .list [_, _, _, .list ds, _, _, _, .list fs] =>
      pure (ds, fs)
    | _ => throw "missing definitions"
  unless globals.isEmpty do throw "global declarations are unsupported"
  let functions ← fns.mapM functionDef
  let ids := functions.map (·.name)
  unless ids.eraseDups.length = ids.length do throw "ambiguous function name"
  return ⟨functions, p.stage == .scala2IR⟩

end GenC
