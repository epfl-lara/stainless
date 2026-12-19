/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC

private def argument (s : String) : IO GenC.Value := do
  if s == "true" then return .bool true
  if s == "false" then return .bool false
  let some i := s.toInt? | throw (IO.userError s!"expected int32 or bool, got {s}")
  return .int i

def main (args : List String) : IO Unit := do
  let path :: rest := args | throw (IO.userError "expected a GenC snapshot")
  let text ← IO.FS.readFile path
  if let ["--check-tail-all", after] := rest then
    let pairs ← IO.ofExcept (GenC.TailRec.Control.checkChanges text (← IO.FS.readFile after))
    for p in pairs do
      let shape := match p.target with
        | .plain _ => "simplified"
        | .forever none _ => "loop"
        | .forever (some _) _ => "labelled"
        | .guarded _ => "guarded"
      IO.println s!"Checked {p.name} ({shape})"
    return
  if let ["--check-tail", after, fn] := rest then
    IO.ofExcept (GenC.TailRec.checkSnapshots fn text (← IO.FS.readFile after))
    IO.println s!"Checked SIR → TIR tail recursion elimination for {fn}"
    return
  let p ← IO.ofExcept (GenC.read text)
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
  | "--check-tail-all" :: _ => throw (IO.userError "expected TIR snapshot")
  | "--check-tail" :: _ => throw (IO.userError "expected TIR snapshot and function name")
  | ["--run"] => throw (IO.userError "missing function name")
  | [out] => IO.FS.writeFile out (GenC.write p)
  | _ => throw (IO.userError "usage: genc FILE [OUTPUT | --run FUNCTION ARGS... | --check-tail TIR FUNCTION | --check-tail-all TIR]")
