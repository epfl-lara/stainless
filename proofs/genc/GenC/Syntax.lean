/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Syntax.Metadata
import XLang.Proofs.RoundTrip

namespace GenC
open XLang

inductive Stage where
  | scala2IR | normalisation | lifting | referencing | structInlining | tailRecElim | ir2C
  deriving DecidableEq, Repr

def stage? : String → Option Stage
  | "Scala2IR" => some .scala2IR
  | "Normalisation" => some .normalisation
  | "Lifting" => some .lifting
  | "Referencing" => some .referencing
  | "StructInlining" => some .structInlining
  | "TailRecElim" => some .tailRecElim
  | "IR2C" => some .ir2C
  | _ => none

inductive Kind where
  | prog | mode | fn | cls | variable | body | alloc | init | zero
  | includeFile | struct | union | data | enum | enumLit | alias
  | ty | arrayTy | classTy | prim | integral | lit | binary | unary
  | expr | decl | block | callable
  deriving BEq, Repr

inductive Field where
  | node (sort : Kind)
  | many (f : Field)
  | opt (f : Field)
  | pair (a b : Field)
  | str | bool | int | integer | char
  deriving Repr

abbrev Rules := Std.HashMap String (List Kind × List Field)

private def constants (sorts : List Kind) (names : List String) :
    List (String × List Kind × List Field) :=
  names.map fun name => (name, sorts, [])

private def ints := ["Int8", "Int16", "Int32", "Int64", "UInt8", "UInt16", "UInt32", "UInt64"]

/-- GenC shares its operators, literals and much of the syntax between IR and CAST.
    The stage selects the meaning of overloaded tags such as Decl and FunType. -/
private def common (c : Bool) : List (String × List Kind × List Field) :=
  let e := Field.node .expr
  let branch := if c then Field.node .block else e
  constants [.mode] ["Define", "Static", "Volatile", "External", "Export", "Const"] ++
  constants [.binary] ["Plus", "Minus", "Times", "Div", "Modulo", "LessThan", "LessEquals",
    "GreaterEquals", "GreaterThan", "Equals", "NotEquals", "And", "Or", "BAnd", "BXor",
    "BOr", "BLeftShift", "BRightShift"] ++
  constants [.unary] ["UMinus", "Not", "BNot"] ++
  constants [.prim, .integral] ("CharType" :: ints.map (· ++ "Type")) ++
  constants [.prim] ["BoolType", "StringType", "UnitType"] ++
  ints.map (fun n => (n ++ "Lit", [.lit], [.integer])) ++
  [("CharLit", [.lit], [.char]), ("StringLit", [.lit], [.str]), ("BoolLit", [.lit], [.bool]),
   ("UnitLit", [.lit], []), ("Lit", [.expr], [.node .lit]),
   ("Block", [.expr, .block], [.many e]), ("Labeled", [.expr], [.str, e]),
   ("Binding", [.expr], [if c then .str else .node .variable]),
   ("FieldAccess", [.expr], [e, .str]), ("ArrayAccess", [.expr], [e, e]),
   ("Ref", [.expr], [e]), ("Deref", [.expr], [e]), ("Assign", [.expr], [e, e]),
   ("BinOp", [.expr], [.node .binary, e, e]), ("UnOp", [.expr], [.node .unary, e]),
   ("MemSet", [.expr], [e, e, e]), ("SizeOf", [.expr], [.node .ty]),
   ("If", [.expr], [e, branch]), ("IfElse", [.expr], [e, branch, branch]),
   ("While", [.expr], [e, branch]), ("Goto", [.expr], [.str]),
   ("Break", [.expr], []), ("Continue", [.expr], []),
   ("Return", [.expr], [e]), ("Assert", [.expr], [e])]

private def withModes (s : Kind) : Field := .many (.pair (.node s) (.many (.node .mode)))

def irSchema : Rules := .ofList (common false ++
  [("Prog", [.prog], [withModes .decl, .many (.node .fn), .many (.node .cls)]),
   ("FunDef", [.fn], [.str, .node .ty, .many (.node .variable), .many (.node .variable),
      .node .body, .bool, .bool]),
   ("FunDropped", [.body], [.bool]), ("FunBodyAST", [.body], [.node .expr]),
   ("FunBodyManual", [.body], [.many .str, .many .str, .str]),
   ("ClassDef", [.cls], [.str, .opt .str, withModes .variable, .bool, .bool, .bool]),
   ("ValDef", [.variable], [.str, .node .ty, .bool]),
   ("PrimitiveType", [.ty], [.node .prim]),
   ("FunType", [.ty], [.many (.node .ty), .many (.node .ty), .node .ty]),
   ("ClassType", [.ty, .classTy], [.str]),
   ("ArrayType", [.ty, .arrayTy], [.node .ty, .opt .int]),
   ("ReferenceType", [.ty], [.node .ty]),
   ("TypeDefType", [.ty], [.str, .str, .opt .str, .bool]),
   ("DroppedType", [.ty], []), ("NoType", [.ty], []),
   ("Decl", [.expr, .decl], [.node .variable, .opt (.node .expr)]),
   ("FunVal", [.expr, .callable], [.str]), ("FunRef", [.expr, .callable], [.node .expr]),
   ("App", [.expr], [.node .callable, .many (.node .expr), .many (.node .expr)]),
   ("Construct", [.expr], [.str, .many (.node .expr)]),
   ("ArrayInit", [.expr], [.node .alloc]),
   ("ArrayAllocStatic", [.alloc], [.node .arrayTy, .int, .node .init]),
   ("ArrayAllocVLA", [.alloc], [.node .arrayTy, .node .expr, .node .expr]),
   ("Left", [.init], [.node .zero]), ("Zero", [.zero], []),
   ("Right", [.init], [.many (.node .expr)]),
   ("ArrayLength", [.expr], [.node .expr]),
   ("IsA", [.expr], [.node .expr, .node .classTy]), ("AsA", [.expr], [.node .expr, .node .classTy]),
   ("IntegralCast", [.expr], [.node .expr, .node .integral])])

def cSchema : Rules := .ofList (common true ++
  [("Prog", [.prog], [.many (.node .includeFile), .many (.node .includeFile), withModes .decl,
      .many (.node .alias), .many (.node .enum), .many (.node .data), .many (.node .fn)]),
   ("Include", [.includeFile], [.str]),
   ("Fun", [.fn], [.str, .node .ty, .many (.node .variable), .node .body, .bool, .bool]),
   ("Left", [.body], [.node .block]), ("Right", [.body], [.str]),
   ("Var", [.variable], [.str, .node .ty]),
   ("TypeDef", [.ty, .alias], [.str, .str, .bool]), ("Primitive", [.ty], [.node .prim]),
   ("Pointer", [.ty], [.node .ty]), ("FunType", [.ty], [.node .ty, .many (.node .ty)]),
   ("Struct", [.ty, .data, .struct], [.str, withModes .variable, .bool, .bool]),
   ("Union", [.ty, .data, .union], [.str, withModes .variable, .bool]),
   ("Enum", [.ty, .enum], [.str, .many (.node .enumLit)]),
   ("EnumLiteral", [.expr, .enumLit], [.str]),
   ("FixedArrayType", [.ty], [.node .ty, .int]),
   ("IncompleteArrayType", [.ty], [.node .ty]),
   ("Decl", [.expr, .decl], [.str, .node .ty, .opt (.node .expr)]),
   ("DeclArrayStatic", [.expr], [.str, .node .ty, .int, .many (.node .expr)]),
   ("ArrayStatic", [.expr], [.node .ty, .many (.node .expr)]),
   ("DeclArrayVLA", [.expr], [.str, .node .ty, .node .expr, .str, .node .expr]),
   ("StructInit", [.expr], [.node .struct, .many (.node .expr)]),
   ("UnionInit", [.expr], [.node .union, .str, .node .expr]),
   ("Call", [.expr], [.node .expr, .many (.node .expr)]), ("Cast", [.expr], [.node .expr, .node .ty])])

def checkField (rules : Rules) : Nat → Field → SExpr → Except String Unit
  | 0, _, _ => .error "unexpected end of tree"
  | d+1, f, x => do
    match f, x with
    | .node s, .list (.atom tag :: args) =>
      let some (sorts, fields) := rules[tag]? | throw s!"unknown GenC constructor {tag}"
      unless sorts.contains s do throw s!"unexpected {tag} in {repr s}"
      unless fields.length == args.length do throw s!"wrong arity of {tag}"
      for a in args, field in fields do checkField rules d field a
    | .many field, .list xs => for a in xs do checkField rules d field a
    | .opt _, .list [] => pure ()
    | .opt field, .list [a] => checkField rules d field a
    | .pair l r, .list [a, b] => checkField rules d l a; checkField rules d r b
    | .str, a => unless a.isMetadata do throw "invalid quoted identifier or string"
    | .int, a => unless a.isInt32 do throw "invalid Scala Int"
    | .bool, .atom "true" | .bool, .atom "false" => pure ()
    | .integer, .atom s => unless s.toInt?.isSome do throw "invalid integer"
    | .char, .atom s => unless s.toNat?.any (· < 65536) do throw "invalid Char"
    | _, _ => throw s!"expected {repr f}"

def validate (x : SExpr) : Except String Stage := do
  let .list [.atom "stainless-genc", .atom "1", .atom name, tree] := x
    | throw "expected a version 1 GenC program"
  let some stage := stage? name | throw s!"unknown GenC phase {name}"
  checkField (if stage = .ir2C then cSchema else irSchema) tree.depth (.node .prog) tree
  return stage

structure Program where
  stage : Stage
  tree : SExpr
  spelled : tree.spelled = true
  checked : validate tree = .ok stage

def read (s : String) : Except String Program :=
  match SExpr.parse s with
  | .error e => .error e
  | .ok t =>
    if h : t.spelled then
      match hv : validate t with
      | .error e => .error e
      | .ok stage => .ok ⟨stage, t, h, hv⟩
    else .error "malformed token"

def write (p : Program) := p.tree.render

theorem read_write (p : Program) : read (write p) = .ok p := by
  simp [read, write, SExpr.parse_render p.tree p.spelled, p.spelled]
  split
  · rename_i msg h
    rw [p.checked] at h
    contradiction
  · rename_i s h
    rw [p.checked] at h
    cases h
    rfl

theorem write_injective : Function.Injective write := by
  intro x y e
  have h := read_write x
  rw [e, read_write y] at h
  exact (Except.ok.inj h).symm

end GenC
