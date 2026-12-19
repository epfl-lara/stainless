/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Syntax.Metadata
import XLang.Syntax.Schema
import XLang.Syntax.Version
import XLang.Proofs.RoundTrip

namespace XLang
open SExpr

abbrev Keys := Std.HashSet String

structure Tables where
  files : Keys
  symbols : Keys
  identifiers : Keys

private def table (name : String) (rows : List SExpr) (valid : List SExpr → Bool) :
    Except String Keys := do
  let mut seen : Keys := {}
  for row in rows do
    let .list (.atom key :: fields) := row | throw s!"invalid {name} entry"
    unless (atom key).isKey && valid fields do throw s!"invalid {name} entry {key}"
    if seen.contains key then throw s!"duplicate {name} key {key}"
    seen := seen.insert key
  return seen

def Tables.read (fs ss ids : List SExpr) : Except String Tables := do
  let files ← table "file" fs fun
    | [s] => s.isMetadata
    | _ => false
  let symbols ← table "symbol" ss fun
    | [.list path] => !path.isEmpty && path.all isMetadata
    | _ => false
  let identifiers ← table "identifier" ids fun
    | [name, i] => name.isMetadata && i.isInt32
    | [name, i, .atom sym] => name.isMetadata && i.isInt32 && symbols.contains sym
    | _ => false
  return ⟨files, symbols, identifiers⟩

def position (t : Tables) : SExpr → Bool
  | .list (.atom file :: coords) =>
    t.files.contains file && (coords.length == 3 || coords.length == 6) && coords.all isInt32
  | _ => false

def fieldsOnly (xs : List SExpr) : List SExpr :=
  match xs.reverse with
  | _ :: .atom ":pos" :: rest => rest.reverse
  | _ => xs

private def fits (bits : String) (width : Int) : Bool :=
  width > 0 && ((bits.drop 2).dropWhile (· == '0')).toString.length ≤ width.toNat

private def checkExtra (tag : String) (args : List SExpr) : Except String Unit := do
  match tag, args with
  | "bv", [_, .atom bits, .atom w] =>
    unless fits bits (w.toInt?.getD 0) do throw "invalid bit-vector width"
  | "fp", [.atom e, .atom s, .atom bits] =>
    let a := e.toInt?.getD 0
    let b := s.toInt?.getD 0
    unless a > 0 && b > 0 && fits bits (a+b) do throw "invalid floating-point width"
  | "large-array", .list entries :: _ =>
    let mut seen : Std.HashSet Int := {}
    for pair in entries do
      let .list [.atom idx, _] := pair | throw "bad array entry"
      let some i := idx.toInt? | throw "bad array index"
      if seen.contains i then throw s!"duplicate array index {idx}"
      seen := seen.insert i
  | _, _ => pure ()

/-- One layer of the schema is consumed for each descent into a list.
The depth comes from the document, so there is no fixed nesting cutoff. -/
def checkField (t : Tables) : Nat → Field → SExpr → Except String Unit
  | 0, _, _ => .error "missing field"
  | d+1, field, x => do
    match field, x with
    | .node sort, .list (.atom tag :: xs) =>
      let some spec := schema[tag]? | throw s!"unknown constructor {tag}"
      unless spec.sorts.contains sort do throw s!"expected {sort}, got {tag}"
      let n := spec.fields.length
      let args := xs.take n
      unless args.length == n do throw s!"too few fields in {tag}"
      match xs.drop n with
      | [] => pure ()
      | [.atom ":pos", p] =>
        unless spec.position && position t p do throw s!"invalid position in {tag}"
      | _ => throw s!"extra fields in {tag}"
      for f in spec.fields, a in args do checkField t d f a
      checkExtra tag args
    | .many f, .list xs => for a in xs do checkField t d f a
    | .opt _, .list [] => pure ()
    | .opt f, .list [a] => checkField t d f a
    | .pair a b, .list [l, r] => checkField t d a l; checkField t d b r
    | .id, .atom ref => unless t.identifiers.contains ref do throw s!"unknown identifier {ref}"
    | .bool, .atom "true" | .bool, .atom "false" => pure ()
    | .int32, a => unless a.isInt32 do throw "expected an Int32"
    | .integer, .atom s => unless s.toInt?.isSome do throw "expected an integer"
    | .char, .atom s => unless s.toNat?.any (· < 65536) do throw "invalid character"
    | .quoted, a => unless a.isMetadata do throw "invalid metadata string"
    | .bits, .atom s =>
      unless s.startsWith "#b" && s.length > 2 && (s.drop 2).toString.toList.all
        (fun c => c == '0' || c == '1') do throw "expected binary digits"
    | _, _ => throw s!"expected {repr field}"

/-- Snapshot structure, separate from Scala typing and verification. -/
def validateFields (doc : SExpr) : Except String Unit := do
  let .list (.atom "stainless-program" :: .atom v :: .atom "xlang" ::
    .list (.atom "files" :: fs) :: .list (.atom "symbols" :: ss) ::
    .list (.atom "identifiers" :: ids) :: units) := doc | throw "expected XLang snapshot"
  unless v == version do throw s!"unsupported XLang version {v}"
  let t ← Tables.read fs ss ids
  let mut seen : Keys := {}
  for u in units do
    let .list [.atom "unit", path, root, .list cs, .list fns, .list ts] := u
      | throw "expected a compilation unit"
    unless path.isMetadata do throw "invalid unit path"
    checkField t root.depth (.node "UnitDef") root
    for (sort, defs) in [("ClassDef", cs), ("FunDef", fns), ("TypeDef", ts)] do
      for defn in defs do
        checkField t defn.depth (.node sort) defn
        let .list (_ :: .atom id :: _) := defn | throw "missing definition identifier"
        if seen.contains id then throw s!"duplicate definition {id}"
        seen := seen.insert id

def validate (doc : SExpr) : Except String Unit :=
  if doc.spelled then validateFields doc else .error "malformed token"

/-- A checked, lossless tree. Keeping the tables and syntax in one place
makes reference sharing and the spelling of metadata part of equality. -/
structure Program where
  tree : SExpr
  checked : validate tree = .ok ()

def read (s : String) : Except String Program :=
  match parse s with
  | .error msg => .error msg
  | .ok tree =>
    match h : validate tree with
    | .error msg => .error msg
    | .ok () => .ok ⟨tree, h⟩

def write (p : Program) := p.tree.render

theorem read_write (p : Program) : read (write p) = .ok p := by
  have hs : p.tree.spelled = true := by
    have h := p.checked
    unfold validate at h
    split at h <;> first | assumption | contradiction
  simp [read, write, parse_render p.tree hs]
  split
  · rename_i msg h
    rw [p.checked] at h
    contradiction
  · rfl

theorem write_injective : Function.Injective write := by
  intro x y h
  have h' := read_write x
  rw [h, read_write y] at h'
  exact (Except.ok.inj h').symm

end XLang
