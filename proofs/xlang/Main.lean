/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang

def main (args : List String) : IO UInt32 := do
  let input :: rest := args | IO.eprintln "usage: xlang FILE [OUTPUT]"; return 2
  let result := XLang.read (← IO.FS.readFile input)
  if let .error msg := result then
    IO.eprintln msg
    return 1
  let .ok p := result | return 1
  match rest with
  | [] => IO.println "Valid XLang snapshot"
  | [path] => IO.FS.writeFile path (XLang.write p)
  | _ => IO.eprintln "usage: xlang FILE [OUTPUT]"; return 2
  return 0
