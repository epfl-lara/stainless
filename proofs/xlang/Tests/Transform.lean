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
