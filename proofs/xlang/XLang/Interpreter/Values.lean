/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Read

namespace XLang.Runtime

inductive Value where
  | unit
  | int (n : Int)
  | bool (b : Bool)
  | bv (signed : Bool) (width : Nat) (n : Int)
  | char (c : Nat)
  | str (chars : List Int)
  | tuple (vs : List Value)
  | data (tag : String) (fields : List Value)
  | closure (params : List String) (body : SExpr) (captured : List (String × Value))
  | recGroup (defs : List SExpr) (captured : List (String × Value))
  | array (xs : List Value)
  | set (xs : List Value)
  | bag (counts : List (Value × Int))
  | map (entries : List (Value × Value)) (fallback : Value)
  | ref (address : Nat)
  | cell (address : Nat)
  deriving Repr, BEq, Inhabited

inductive Signal where
  | stuck (reason : String)
  | exhausted
  | unsupported (feature : String)
  | returned (v : Value)
  | thrown (v : Value)
  deriving Repr, BEq

abbrev Env := List (String × Value)
abbrev Heap := Array Value
abbrev Exec := ExceptT Signal (StateM Heap)
abbrev Eval := Env → SExpr → Exec Value

def checked (r : Except String α) : Exec α :=
  match r with
  | .ok v => pure v
  | .error msg => throw (.unsupported msg)

def expectBool : Value → Exec Bool
  | .bool b => pure b
  | _ => throw (.stuck "expected Boolean")

def number : Value → Exec Int
  | .int n | .bv _ _ n => pure n
  | _ => throw (.stuck "expected an integer")

def index (v : Value) : Exec Nat := do
  let n ← number v
  if n < 0 then throw (.stuck "negative index")
  return n.toNat

def atIndex (vs : List Value) (i : Nat) : Exec Value :=
  match vs[i]? with
  | some v => pure v
  | none => throw (.stuck "index out of bounds")

def bitvector (s : Bool) (w : Nat) (n : Int) : Value :=
  let mod := (2 : Int) ^ w
  let r := n % mod
  .bv s w (if s && 2*r ≥ mod then r - mod else r)

def int32 (n : Int) : Value := bitvector true 32 n

def bits (s : String) : Int :=
  (s.drop 2).toString.toList.foldl (fun n c => 2*n + if c == '1' then 1 else 0) 0

def primitive (v : Core.Value) : Value :=
  match v with
  | .int n => .int n
  | .bool b => .bool b

def arithmeticResult (a : Value) (r : Core.Result Core.Value) : Exec Value := do
  match r with
  | .ok (.int z) =>
    match a with
    | .bv s w _ => return bitvector s w z
    | _ => return .int z
  | .ok v => return primitive v
  | _ => throw (.stuck "division by zero")

def arithmetic (op : Core.Op) (a b : Value) : Exec Value := do
  let x ← number a
  let y ← number b
  arithmeticResult a (Core.binary op (.int x) (.int y))

/-- Structural equality is restricted to first-order immutable keys.
In particular, comparing captured environments is never function equality. -/
def keyable : Value → Bool
  | .int _ | .unit | .bool _ | .bv .. | .char _ | .str _ => true
  | .tuple xs | .data _ xs => xs.attach.all (fun x => keyable x.val)
  | _ => false
termination_by v => sizeOf v
decreasing_by all_goals have := List.sizeOf_lt_of_mem x.property; simp; omega

def key (v : Value) : Exec Value := do
  unless keyable v do throw (.unsupported "non-structural equality")
  return v

def multiplicity (bag : List (Value × Int)) (k : Value) : Int :=
  (bag.lookup k).getD 0

def select (entries : List (Value × Value)) (fallback k : Value) : Value :=
  (entries.lookup k).getD fallback

def equal (a b : Value) : Exec Bool := do
  match a, b with
  | .set xs, .set ys => return xs.all ys.contains && ys.all xs.contains
  | .bag xs, .bag ys =>
    return (xs ++ ys).all fun (k, _) => multiplicity xs k == multiplicity ys k
  | .map xs d, .map ys e =>
    let ks := (xs ++ ys).map Prod.fst
    unless keyable d && keyable e && (xs ++ ys).all (keyable ·.2) do
      throw (.unsupported "equality of maps with non-structural values")
    if d != e then throw (.unsupported "map equality with different defaults")
    return ks.all fun k => select xs d k == select ys e k
  | _, _ => return (← key a) == (← key b)

def tupleOrData : Value → Exec (List Value)
  | .tuple vs | .data _ vs => pure vs
  | _ => throw (.stuck "expected a product")

def pairValues (sub : SExpr → Exec Value) (ps : List SExpr) : Exec (List (Value × Value)) :=
  ps.mapM fun p => do
    let .list [k,v] := p | throw (.stuck "expected a pair")
    return (← key (← sub k), ← sub v)

def collectionOp (tag : String) (a b : Value) : Exec Value := do
  match tag, a, b with
  | "element-of-set", k, .set xs => return .bool (xs.contains (← key k))
  | "set-add", .set xs, k => return .set ((← key k) :: xs)
  | "subset-of", .set xs, .set ys => return .bool (xs.all ys.contains)
  | "set-union", .set xs, .set ys => return .set (xs ++ ys)
  | "set-intersection", .set xs, .set ys => return .set (xs.filter ys.contains)
  | "set-difference", .set xs, .set ys => return .set (xs.filter (!ys.contains ·))
  | "map-apply", .map xs d, k => return select xs d (← key k)
  | "multiplicity-in-bag", k, .bag xs => return .int (multiplicity xs (← key k))
  | "bag-add", .bag xs, k => return .bag (((← key k), multiplicity xs k + 1) :: xs)
  | _, .bag xs, .bag ys =>
    let op : Int → Int → Int ← match tag with
      | "bag-union" => pure (· + ·)
      | "bag-intersection" => pure min
      | "bag-difference" => pure fun x y => max (x-y) 0
      | _ => throw (.unsupported tag)
    return .bag (((xs ++ ys).map Prod.fst).eraseDups.map fun k =>
      (k, op (multiplicity xs k) (multiplicity ys k)))
  | _, _, _ => throw (.unsupported tag)

end XLang.Runtime
