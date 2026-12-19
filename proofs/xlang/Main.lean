/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang

open XLang

private def argument : String → Except String Core.Value
  | "true" => .ok (.bool true)
  | "false" => .ok (.bool false)
  | s => match s.toInt? with
    | some n => .ok (.int n)
    | none => .error s!"expected a boolean or integer, got {s}"

private def runtimeArg (s : String) : Except String Runtime.Value := do
  if s.startsWith "i32:" then
    let some n := (s.drop 4).toString.toInt? | throw "invalid Int32"
    return Runtime.int32 n
  return Runtime.primitive (← argument s)

private def arguments (p : Program) (name : String) (args : List String) : Except String Unit := do
  let fs ← p.functions
  let id ← p.resolve fs name
  let some f := fs.find? (·.id == id) | throw "missing function"
  unless args.length == f.paramTypes.length do throw s!"expected {f.params.length} arguments"
  for raw in args, t in f.paramTypes do
    match t.view, ← runtimeArg raw with
    | ("Int", _), .int _ | ("Bool", _), .bool _ => pure ()
    | ("BitVec", [.atom "true", .atom "32"]), .bv .. =>
      let some n := (raw.drop 4).toString.toInt? | throw "invalid Int32"
      unless GenC.fits n do throw "Int32 argument out of range"
    | ("BitVec", _), _ => throw "expected a signed Scala Int written as i32:VALUE"
    | (ty, _), _ => throw s!"argument {raw} does not match {ty}"

def main (args : List String) : IO UInt32 := do
  let usage := "usage: xlang FILE [OUTPUT | (--eval|--run) FUNCTION [ARG ...]]"
  let input :: rest := args | IO.eprintln usage; return 2
  match read (← IO.FS.readFile input) with
  | .error msg => IO.eprintln msg; return 1
  | .ok p =>
    if let mode :: name :: raw := rest then
      if mode == "--run" || mode == "--eval" then
        if let .error msg := arguments p name raw then
          IO.eprintln msg
          return 2
    match rest with
    | [] => IO.println "Valid XLang snapshot"
    | ["--eval"] | ["--run"] => IO.eprintln usage; return 2
    | [path] => IO.FS.writeFile path (write p)
    | "--run" :: name :: raw =>
      match (raw.mapM runtimeArg).bind (fun vs => Runtime.execute p name vs 512) with
      | .error msg => IO.eprintln msg; return 2
      | .ok (.error (.unsupported tag), _) => IO.eprintln s!"Unsupported {tag}"; return 2
      | .ok (.error .exhausted, _) => IO.eprintln "Out of fuel"; return 4
      | .ok (.error err, _) => IO.eprintln (repr err); return 3
      | .ok (.ok (.int n), _) | .ok (.ok (.bv _ _ n), _) => IO.println n
      | .ok (.ok (.bool b), _) => IO.println b
      | .ok (.ok v, heap) => IO.println (repr (v, heap))
    | "--eval" :: name :: raw =>
      match (raw.mapM argument).bind (fun vs => Core.execute p name vs 256) with
      | .error msg => IO.eprintln msg; return 2
      | .ok .stuck => IO.eprintln "Stuck"; return 3
      | .ok .outOfFuel => IO.eprintln "Out of fuel"; return 4
      | .ok (.ok (.int n)) => IO.println n
      | .ok (.ok (.bool b)) => IO.println b
    | _ => IO.eprintln usage; return 2
    return 0
