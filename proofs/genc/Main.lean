/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC

private def argument (s : String) : IO GenC.Value := do
  if s == "true" then return .bool true
  if s == "false" then return .bool false
  let some i := s.toInt? | throw (IO.userError s!"expected int32 or bool, got {s}")
  return .int i

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected a GenC snapshot")
  let p ← IO.ofExcept (GenC.read (← IO.FS.readFile path))
  match rest with
  | [] => IO.println s!"{repr p.stage}"
  | "--run" :: fn :: values =>
    let code ← IO.ofExcept (GenC.project p)
    match (GenC.execute code 1024 fn (← values.mapM argument)).1 with
    | .error e => throw (IO.userError s!"{repr e}")
    | .ok (.int i) => IO.println i
    | .ok (.bool b) => IO.println b
    | .ok .unit => IO.println "()"
    | .ok _ => throw (IO.userError "expected scalar result")
  | ["--run"] => throw (IO.userError "missing function name")
  | [out] => IO.FS.writeFile out (GenC.write p)
  | _ => throw (IO.userError "usage: genc FILE [OUTPUT | --run FUNCTION ARGS...]")
