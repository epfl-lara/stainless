/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Syntax.SExpr

namespace XLang.SExpr

private theorem boundary (cs : List Char) :
    cs.foldl Mode.next .boundary = .boundary := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact ih

private theorem scanWord (k : Stack) (m : Mode) (cs rev : List Char)
    (h : (cs.foldl Mode.next m).complete = true) :
    cs.foldl step (.scanning k m rev) =
      .scanning k (cs.foldl Mode.next m) (cs.reverse ++ rev) := by
  induction cs generalizing m rev with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons] at h
    have hn : m.next c ≠ .boundary := by
      intro e
      rw [e, boundary] at h
      contradiction
    rw [List.foldl_cons, step, ite_eq_right hn, ih _ _ h]
    simp

private theorem finishWord (k : Stack) (m : Mode) (s : String) (h : m.complete = true) :
    step (.scanning k m s.toList.reverse) ' ' = ready (k.push (.atom s)) := by
  cases m <;> first | contradiction | simp [step, Mode.next, Mode.complete, delimiter, space, ready]

mutual
theorem scan (x : SExpr) (h : x.spelled = true) (k : Stack) (rest : List Char) :
    (x.emit rest).foldl step (ready k) = rest.foldl step (ready (k.push x)) := by
  cases x with
  | atom s =>
    rw [spelled] at h
    rw [emit, List.foldl_append, ready, scanWord _ _ _ _ h, List.append_nil,
        List.foldl_cons, finishWord _ _ _ h]
  | list xs =>
    rw [spelled] at h
    rw [emit, List.foldl_cons]
    change (emitMany xs (')' :: rest)).foldl step (ready k.enter) = _
    rw [scanMany xs h, List.foldl_cons]
    change rest.foldl step (ready (k.push (.list (xs.reverse ++ []).reverse))) = _
    rw [List.append_nil, List.reverse_reverse]

theorem scanMany (xs : List SExpr) (h : allSpelled xs = true) (k : Stack) (rest : List Char) :
    (emitMany xs rest).foldl step (ready k) =
      rest.foldl step (ready { k with here := xs.reverse ++ k.here }) := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [allSpelled, Bool.and_eq_true] at h
    rw [emitMany, scan x h.1, scanMany xs h.2]
    simp [Stack.push]
end

theorem parse_render (x : SExpr) (h : x.spelled = true) :
    parse x.render = .ok x := by
  rw [parse, render, String.toList_ofList, scan x h]
  rfl

theorem render_injective {x y : SExpr} (hx : x.spelled = true)
    (hy : y.spelled = true) (e : x.render = y.render) : x = y := by
  have h := parse_render x hx
  rw [e, parse_render y hy] at h
  exact (Except.ok.inj h).symm

end XLang.SExpr
