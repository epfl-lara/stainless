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

#guard schema.size == 295
#guard metadata "\"λ\\u{d800}\"\"😀\"" == some [955, 55296, 34, 55357, 56832]
#guard (metadata "\"\\u{fffff}\"").isNone

def document := include_str "Sum.xlang"

#guard (read document).toOption.isSome
#guard [("1 xlang", "2 xlang"), ("(int 5 ", "(int abc "), ("(var i!4", "(var i!400"),
        ("(final)", "(Int)"), ("(int 0", "(int 0 0"), ("(f!0 3", "(f!7 3"),
        ("(i!4 \"n\"", "(i!3 \"n\""), ("(define-fun i!3", "(define-fun i!2"),
        ("(i!4 \"n\"", "(i!4 \"\\u{fffff}\"")].all fun (before, after) =>
  (read (document.replace before after)).toOption.isNone
#print axioms XLang.read_write
