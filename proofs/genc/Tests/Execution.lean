import GenC

open GenC
#print axioms GenC.binary_agrees
#print axioms GenC.store_load
#print axioms GenC.store_other
#print axioms GenC.observe_roundtrip

private def expect (e : Expr) (expected : Except Signal Value) (fuel := 32) : IO Unit := do
  let result := ((eval ⟨[], true⟩ fuel e).run {}).1
  let same := match result, expected with
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false
  unless same do throw (IO.userError s!"expected {repr expected}, got {repr result}")

private def examples (file : String) : IO Unit := do
  let p ← IO.ofExcept (read (← IO.FS.readFile file))
  let code ← IO.ofExcept (project p)
  for n in [-3, 0, 1, 5, 23] do
    let tri := if n > 0 then n * (n+1) / 2 else 0
    for (fn, value) in [("triangular", tri), ("viaCall", tri), ("arraySum", n+6)] do
      let result := (execute code 256 fn [.int n]).1
      unless result.toOption == some (.int value) do
        throw (IO.userError s!"{file} {fn}({n}) gave {repr result}")
  let .error .exhausted := (execute code 3 "viaCall" [.int 20]).1
    | throw (IO.userError "expected fuel exhaustion")
  let .error (.undefined _) := (execute code 256 "arraySum" [.int 2147483647]).1
    | throw (IO.userError "expected overflow")
  IO.println s!"{repr p.stage} passed scalar, call and array examples"

def main (files : List String) : IO Unit := do
  unless !files.isEmpty do throw (IO.userError "expected sample programs")
  for file in files do examples file
  let bad := Expr.bin .div (.int 1) (.int 0)
  expect (.and (.bool false) bad) (.ok (.bool false))
  expect (.or (.bool true) bad) (.ok (.bool true))
  expect (.bin .div (.int (-7)) (.int 3)) (.ok (.int (-2)))
  expect (.bin .rem (.int (-7)) (.int 3)) (.ok (.int (-1)))
  for e in [bad, .bin .rem (.int (-2147483648)) (.int (-1)),
            .bin .sub (.int (-2147483648)) (.int 1)] do
    expect e (.error (.undefined "undefined int32 arithmetic"))
  expect (.loop (.bool true) .cont) (.error .exhausted)
  expect (.loop (.bool true) .brk) (.ok .unit)
  expect (.check (.bool false)) (.error .assertion)
  expect (.unsupported "foreign") (.error (.unsupported "foreign"))
  let x := identifier "x"
  let p := identifier "p"
  let a := Expr.array 1 [.int 2]
  for n in [-1, 1] do expect (.index a (.int n)) (.error (.undefined "array index out of bounds"))
  expect (.block [.decl x .i32 none, .var x]) (.error (.undefined "uninitialized read"))
  expect (.block [.decl x .i32 (some (.int 1)), .decl p .pointer (some (.ref (.var x))),
    .block [.decl x .i32 (some (.int 2)), .assign (.deref (.var p)) (.int 3)], .var x]) (.ok (.int 3))
  expect (.block [.decl x .array (some a), .decl p .array (some (.var x)),
    .assign (.index (.var p) (.int 0)) (.int 5), .index (.var x) (.int 0)]) (.ok (.int 5))
