import XLang

open XLang SExpr

def roundTrip (input : String) : Bool :=
  match parse input with
  | .ok x => x.spelled && (parse x.render).toOption == some x
  | .error _ => false

#guard roundTrip "(a (b c) () (d))"
#guard roundTrip "; comment\n(x ; comment\n \"a ; ((\"\"b\" #b0001 -12) ; end"
#guard roundTrip "λ"
#guard roundTrip "(file \"\\u{d800}\")"
#guard ["(", ")", "(a) b", "", ";", "(a \"x)", "a(b)"].all (parse · |>.toOption.isNone)
#print axioms XLang.SExpr.parse_render
