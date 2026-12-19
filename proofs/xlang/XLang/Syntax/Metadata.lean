/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Syntax.SExpr

namespace XLang

/-- Decode metadata into code units, including unpaired UTF-16 surrogates.
String literals in expressions use a separate sequence of integers. -/
def metadata (s : String) : Option (List UInt16) :=
  match s.toList with
  | '"' :: cs => go cs []
  | _ => none
where
  digit (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - 48)
    else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87)
    else none
  go : List Char → List UInt16 → Option (List UInt16)
    | ['"'], acc => some acc.reverse
    | '"' :: '"' :: cs, acc => go cs (34 :: acc)
    | '"' :: _, _ => none
    | '\\' :: 'u' :: '{' :: cs, acc => hex cs acc 0 0
    | '\\' :: _, _ => none
    | c :: cs, acc =>
      if c.toNat < 65536 then go cs (c.toNat.toUInt16 :: acc)
      else
        let n := c.toNat - 65536
        go cs ((56320 + n % 1024).toUInt16 :: (55296 + n / 1024).toUInt16 :: acc)
    | [], _ => none
  hex : List Char → List UInt16 → Nat → Nat → Option (List UInt16)
    | '}' :: cs, acc, n, i => if i = 0 then none else go cs (n.toUInt16 :: acc)
    | c :: cs, acc, n, i => do
      guard (i < 4)
      hex cs acc (n * 16 + (← digit c)) (i + 1)
    | [], _, _, _ => none

def SExpr.isMetadata : SExpr → Bool
  | .atom s => (metadata s).isSome
  | _ => false

def SExpr.isInt32 : SExpr → Bool
  | .atom s => s.toInt?.any fun i => -2147483648 ≤ i && i < 2147483648
  | _ => false

def SExpr.isKey : SExpr → Bool
  | .atom s => !s.startsWith "\""
  | _ => false

def SExpr.atom? : SExpr → Option String
  | .atom s => some s
  | _ => none

def SExpr.items : SExpr → List SExpr
  | .list xs => xs
  | _ => []

def SExpr.depth (x : SExpr) : Nat :=
  match x with
  | .atom _ => 1
  | .list xs => 1 + xs.attach.foldl (fun n y => max n (depth y.val)) 0
termination_by sizeOf x
decreasing_by
  have := List.sizeOf_lt_of_mem y.property
  simp only [SExpr.list.sizeOf_spec]
  omega

end XLang
