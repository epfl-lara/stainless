import XLang

open XLang XLang.Runtime

private def test (p : Program) (name : String) (xs args : List Int)
    (expected : Value) (after : List Int) : IO Unit := do
  let vs := Value.array (xs.map int32) :: args.map int32
  let .ok (outcome, heap) := Runtime.execute p name vs 512 | throw (IO.userError s!"cannot link {name}")
  unless outcome.toOption == some expected && heap[0]? == some (.array (after.map int32)) do
    throw (IO.userError s!"{name} failed on {xs}, got {repr outcome} and {repr heap[0]?}")

  let some (Value.array vs) := (heap[0]? : Option Value) | throw (IO.userError "missing array")
  let result := match outcome with
    | .ok (.bv _ _ n) => [n]
    | _ => []
  let contents := vs.filterMap fun v => match v with
    | .bv _ _ n => some n
    | _ => none
  let row := Int.ofNat xs.length :: xs ++ args ++ result ++ contents
  IO.println (String.intercalate " " (name :: row.map toString))

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected an ArrayAlgorithms snapshot")
  let .ok p := read (← IO.FS.readFile path) | throw (IO.userError "invalid snapshot")
  for xs in [[], [4], [4,-2,1,1,5], [0,3,-4,-5], [2147483647,1]] do
    test p "reverse" xs [] .unit xs.reverse
    let sorted := xs.mergeSort
    test p "insertionSort" xs [] .unit sorted
    for k in [-5,1,2,9] do
      let answer := (sorted.idxOf? k).map Int.ofNat |>.getD (-1)
      test p "binarySearch" sorted [k] (int32 answer) sorted
    let sum := xs.foldl (fun n x => max (-2147483648) (min 2147483647 (n+x))) 0
    test p "sum" xs [] (int32 sum) xs
