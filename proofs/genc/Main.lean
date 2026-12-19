/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected a GenC snapshot")
  let p ← IO.ofExcept (GenC.read (← IO.FS.readFile path))
  match rest with
  | [] => IO.println s!"{repr p.stage}"
  | [out] => IO.FS.writeFile out (GenC.write p)
  | _ => throw (IO.userError "usage: genc FILE [OUTPUT]")
