import XLang

open XLang XLang.Core

def sample := read (include_str "Sum.xlang")
def sumRun (x : Int) (fuel : Nat) :=
  (sample.bind fun p => execute p "sum" [.int x] fuel).toOption

#guard sumRun 5 6 == some (.ok (.int 15))
#guard sumRun 5 5 == some .outOfFuel
#guard sumRun (-1) 6 == some .stuck
#guard sumRun 0 1 == some (.ok (.int 0))
#guard (sample.bind fun p => execute p "testSum" [] 7).toOption == some (.ok (.int 15))
#guard (sample.bind fun p => execute p "missing" [] 7).toOption.isNone

#guard binary .div (.int (-7)) (.int 3) == .ok (.int (-2))
#guard binary .rem (.int (-7)) (.int (-3)) == .ok (.int (-1))
#guard binary .div (.int 1) (.int 0) == .stuck
#guard eval (run [] 0) [] (.ensuring (.lit (.int 3)) "r" (.lit (.bool false))) == .stuck
#guard eval (run [] 0) [] (.ite (.lit (.bool true)) (.lit (.int 3)) (.call "never" [])) ==
  .ok (.int 3)

def addCaptured : Closure := ⟨["x"], .bin .add (.var "x") (.var "y"),
  [("x", .int 100), ("y", .int 4)]⟩
#guard addCaptured.apply [] [.int 3] 1 == .ok (.int 7)
#guard addCaptured.apply [] [] 1 == .stuck
#guard addCaptured.apply [] [.int 3] 0 == .outOfFuel
