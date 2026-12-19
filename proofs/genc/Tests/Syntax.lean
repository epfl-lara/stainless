import GenC.Syntax

open GenC

#check @read_write
#print axioms GenC.read_write
#print axioms GenC.write_injective

def check (s : String) : IO Unit := do
  let .ok p := read s | throw (IO.userError "expected a program")
  let .ok q := read (write p) | throw (IO.userError "unreadable serialization")
  unless p.stage == q.stage && p.tree == q.tree do throw (IO.userError "lost tree data")

def main (files : List String) : IO Unit := do
  for file in files do
    let text ← IO.FS.readFile file
    if let .error e := read text then throw (IO.userError s!"{file}: {e}")
    check text
  check "(stainless-genc 1 Scala2IR (Prog () () ((ClassDef \"Pair\" () () false true false))))"
  check "(stainless-genc 1 IR2C (Prog () () () () () () ((Fun \"f\" (Primitive (UnitType)) () (Right \"say \"\"hi\"\"\\u{a}\") false false))))"
  for s in ["(stainless-genc 2 Scala2IR (Prog () () ()))",
            "(stainless-genc 1 Unknown (Prog () () ()))",
            "(stainless-genc 1 IR2C (Prog () () ()))",
            "(stainless-genc 1 Scala2IR (Prog () ((Return (Lit (Int32Lit 1)))) ()))",
            "(stainless-genc 1 Scala2IR (Prog () () ((ClassDef bad () () false true false))))",
            "(stainless-genc 1 Normalisation (Prog () () ())) trailing"] do
    if let .ok _ := read s then throw (IO.userError s!"accepted invalid program {s}")
