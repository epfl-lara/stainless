import XLang

open XLang XLang.Core
def assignment := "(let-var (val x (Int) ()) (int 4) (block ((assign (var x (Int) ()) (+ (var x (Int) ()) (int 5)))) (var x (Int) ())))"

def lowered : Except String (Result Value) := do
  let e ← SExpr.parse assignment
  let b ← Block.project e.depth e
  return eval (run [] 0) [] (simplify b.lower)

#guard lowered.toOption == some (.ok (.int 9))
#print axioms XLang.Core.run_simplified
#print axioms XLang.Core.Block.lower_correct
#guard GenC.cStep .div (-7) 3 == some (-2)
#guard GenC.cStep .rem (-7) 3 == some (-1)
#guard GenC.cStep .mul 65536 65536 == none
#guard GenC.cStep .rem (-2147483648) (-1) == none
#guard GenC.cStep .div 4 0 == none
#print axioms XLang.GenC.arithmetic_eq
#print axioms XLang.Runtime.direct_call_eq
