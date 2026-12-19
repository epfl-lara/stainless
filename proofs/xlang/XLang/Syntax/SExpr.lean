/- Copyright 2009-2026 EPFL, Lausanne -/
import Std

namespace XLang

/-- A leaf keeps its original spelling, including quotes. In particular an
escaped surrogate in JVM metadata is never coerced to a Unicode scalar. -/
inductive SExpr where
  | atom (text : String)
  | list (items : List SExpr)
  deriving Inhabited, Repr, BEq

namespace SExpr

inductive Mode where
  | start | bare | quoted | closed | boundary
  deriving DecidableEq, Repr

def space (c : Char) : Bool :=
  c.isWhitespace || c == '\r' || c == '\x0c' || c == '\x0b'

def Mode.next (m : Mode) (c : Char) : Mode :=
  match m with
  | .boundary => .boundary
  | .quoted => if c == '"' then .closed else .quoted
  | .closed => if c == '"' then .quoted else .boundary
  | .start | .bare =>
    if c == '"' then (if m == .start then .quoted else .boundary)
    else if space c || c == '(' || c == ')' || c == ';' then .boundary
    else .bare

def Mode.complete : Mode → Bool
  | .bare | .closed => true
  | _ => false

mutual
def spelled : SExpr → Bool
  | .atom s => (s.toList.foldl Mode.next .start).complete
  | .list xs => allSpelled xs

def allSpelled : List SExpr → Bool
  | [] => true
  | x :: xs => x.spelled && allSpelled xs
end

/-- A stack frame holds the preceding siblings in reverse document order. -/
structure Stack where
  here : List SExpr := []
  outer : List (List SExpr) := []

def Stack.push (k : Stack) (x : SExpr) : Stack := { k with here := x :: k.here }
def Stack.enter (k : Stack) : Stack := ⟨[], k.here :: k.outer⟩

inductive State where
  | scanning (k : Stack) (mode : Mode) (rev : List Char)
  | comment (k : Stack)
  | error (message : String)

def ready (k : Stack) : State := .scanning k .start []

def delimiter (k : Stack) (c : Char) : State :=
  if space c then ready k
  else if c == ';' then .comment k
  else if c == '(' then ready k.enter
  else if c == ')' then
    match k.outer with
    | [] => .error "unexpected closing parenthesis"
    | prev :: rest => ready ⟨.list k.here.reverse :: prev, rest⟩
  else .error "expected a separator"

def step : State → Char → State
  | .error msg, _ => .error msg
  | .comment k, c => if c == '\n' then ready k else .comment k
  | .scanning k m rev, c =>
    let n := m.next c
    if n = .boundary then
      let k' := if m.complete then k.push (.atom (String.ofList rev.reverse)) else k
      delimiter k' c
    else .scanning k n (c :: rev)

def finish : State → Except String SExpr
  | .error msg => .error msg
  | .comment k | .scanning k .start _ =>
    match k with
    | ⟨[x], []⟩ => .ok x
    | ⟨_, []⟩ => .error "expected exactly one expression"
    | _ => .error "unclosed list"
  | _ => .error "unterminated string"

def parse (s : String) : Except String SExpr :=
  finish (step (s.toList.foldl step (ready {})) '\n')

/- Render with a continuation to avoid repeated concatenation of subtrees.
The separator after every atom prevents adjacent quoted strings from fusing. -/
mutual
def emit : SExpr → List Char → List Char
  | .atom s, rest => s.toList ++ ' ' :: rest
  | .list xs, rest => '(' :: emitMany xs (')' :: rest)

def emitMany : List SExpr → List Char → List Char
  | [], rest => rest
  | x :: xs, rest => x.emit (emitMany xs rest)
end

def render (x : SExpr) : String := .ofList (x.emit ['\n'])

end SExpr
end XLang
