/- Read the XLang interpreter's observations in the same format as
   proofs/xlang/Tests/GenC.c. The initial buffer occupies addresses [0, n). -/
import GenC
open GenC

private def check (code : Code) (stage : Stage) (row : String) : IO Unit := do
  let fn :: fields := row.splitOn " " | throw (IO.userError "empty observation")
  let some (n :: data) := fields.mapM String.toInt? | throw (IO.userError "invalid observation")
  let len := n.toNat
  let initial := (data.take len).map Value.int
  let extra := (data.drop len).take (if fn == "binarySearch" then 1 else 0)
  let outputs := data.drop (len + extra.length)
  let returnsInt := fn == "binarySearch" || fn == "sum"
  let expected := if returnsInt then Value.int (outputs.headD 0) else Value.unit
  let after := (outputs.drop (if returnsInt then 1 else 0)).map Value.int
  unless after.length == len do throw (IO.userError "wrong buffer length")
  let a := Value.buffer 0 len
  let memory := initial.toArray
  -- In C, the data field points to the whole array.
  let (arg, memory) := if stage == .ir2C then
      (Value.record [(identifier "data", .ptr memory.size), (identifier "length", .int n)], memory.push a)
    else (a, memory)
  let (r, s) := execute code 512 fn (arg :: extra.map Value.int) { memory }
  let actual := s.memory.toList.take len
  unless r.toOption == some expected && actual == after do
    throw (IO.userError s!"{repr stage} {row} gave {repr r}, {repr actual}")

def main (args : List String) : IO Unit := do
  let observations :: files := args | throw (IO.userError "missing observations")
  let rows := (← IO.FS.lines observations)
  unless rows.size == 35 && files.length == 7 do throw (IO.userError "incomplete test matrix")
  for path in files do
    let p ← IO.ofExcept (read (← IO.FS.readFile path))
    let code ← IO.ofExcept (project p)
    for row in rows do check code p.stage row
    IO.println s!"{repr p.stage} agreed with XLang on {rows.size} results and buffers"
