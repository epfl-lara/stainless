/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang

open XLang

private def argument : String → Except String Core.Value
  | "true" => .ok (.bool true)
  | "false" => .ok (.bool false)
  | s => match s.toInt? with
    | some n => .ok (.int n)
    | none => .error s!"expected a boolean or integer, got {s}"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: xlang FILE [OUTPUT | --eval FUNCTION [ARG ...]]"
  let input :: rest := args | IO.eprintln usage; return 2
  match read (← IO.FS.readFile input) with
  | .error msg => IO.eprintln msg; return 1
  | .ok p =>
    match rest with
    | [] => IO.println "Valid XLang snapshot"
    | ["--eval"] => IO.eprintln usage; return 2
    | [path] => IO.FS.writeFile path (write p)
    | "--eval" :: name :: raw =>
      match (raw.mapM argument).bind (fun vs => Core.execute p name vs 256) with
      | .error msg => IO.eprintln msg; return 2
      | .ok .stuck => IO.eprintln "Stuck"; return 3
      | .ok .outOfFuel => IO.eprintln "Out of fuel"; return 4
      | .ok (.ok (.int n)) => IO.println n
      | .ok (.ok (.bool b)) => IO.println b
    | _ => IO.eprintln usage; return 2
    return 0
