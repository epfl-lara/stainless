/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Equivalent
import Stainless.Founded
import Stainless.Classes

/-!
# Equivalent questions

Two questions of types or truth are equivalent (`QE`) when they ask the same of equivalent
values, at types or expressions that match, in environments that give equivalent values to the
variables that the match pairs. Shapes ignore the values of variables, so equivalent questions
of shapes are at the same types. Determination gives equivalent questions the same answers
(`det_of_sim`) where the definition of each question simulates that of an equivalent one
(`Sim`): with answers that are ordered on equivalent questions, one way on those that the
definition consults positively and the other way on those that it consults negatively, the
definitions are ordered alike.

Guarded evaluation asks only of the assumptions of propositions, which the semantics answers
alike for all the propositions of a class (`Chain`). So evaluation with answers ordered on these
classes keeps the order of its results, where the functions of the oracle that aren't questions
respect equivalent values (`RespectsValues`): `eval_fw` and `eval_bw`.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The functions of the oracle that aren't questions give the same answers on equivalent
values. -/
structure RespectsValues (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) (a b a2 b2 : Value),
    respects_value_eq O P fuel a b a2 b2 = true
  set_contains : ∀ (P : Program) (fuel : Int) (xs : List Value) (v : Value) (ys : List Value)
    (w : Value), respects_set_contains O P fuel xs v ys w = true
  subset : ∀ (P : Program) (fuel : Int) (xs ys xs2 ys2 : List Value),
    respects_subset O P fuel xs ys xs2 ys2 = true
  bag_get : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (ys : List BagEntry)
    (w : Value), respects_bag_get O P fuel xs v ys w = true
  map_get : ∀ (P : Program) (fuel : Int) (xs : List MapEntry) (k d : Value) (ys : List MapEntry)
    (l e : Value), respects_map_get O P fuel xs k d ys l e = true
  resolve : ∀ (tys1 : List TypeBinding) (t : Ty) (tys2 : List TypeBinding) (u : Ty),
    respects_resolve O tys1 t tys2 u = true
  resolve_all : ∀ (tys1 : List TypeBinding) (ts : List Ty) (tys2 : List TypeBinding) (us : List Ty),
    respects_resolve_all O tys1 ts tys2 us = true
  admits : ∀ (P : Program) (t : Ty) (v w : Value), respects_admits O P t v w = true

theorem Oracle.Respects.values {O : Oracle} (h : O.Respects) : RespectsValues O :=
  ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get, h.resolve, h.resolve_all, h.admits⟩

/-! ## Classes of propositions

Guarded evaluation reads the oracle's answers to the assumptions of propositions, which the
semantics gives alike to all the propositions of a class: those that a chain of equivalences
links (`Chain`). -/

/-- `v` and `w` are of a class: a chain of equivalences links them. -/
def Chain (v w : Value) : Prop := ∃ vs, equiv_chain v vs w = true

theorem link_symm {v w : Value} (h : (equiv_value v w || equiv_value w v) = true) :
    (equiv_value w v || equiv_value v w) = true := by
  simp only [Bool.or_eq_true] at h ⊢; exact h.symm

theorem chain_append : ∀ (xs : List Value) {a m b : Value} {ys : List Value},
    equiv_chain a xs m = true → equiv_chain m ys b = true → equiv_chain a (xs ++ m :: ys) b = true
  | [], a, m, b, ys, h1, h2 => by
    simp only [equiv_chain] at h1
    simp only [List.nil_append, equiv_chain, h1, h2, Bool.and_self]
  | u :: xs, a, m, b, ys, h1, h2 => by
    simp only [equiv_chain, Bool.and_eq_true] at h1
    simp only [List.cons_append, equiv_chain, h1.1, Bool.true_and]
    exact chain_append xs h1.2 h2

theorem Chain.trans {a m b : Value} (h1 : Chain a m) (h2 : Chain m b) : Chain a b := by
  obtain ⟨xs, h1⟩ := h1
  obtain ⟨ys, h2⟩ := h2
  exact ⟨_, chain_append xs h1 h2⟩

theorem Chain.of_link {v w : Value} (h : (equiv_value v w || equiv_value w v) = true) : Chain v w :=
  ⟨[], by simpa [equiv_chain] using h⟩

theorem Chain.of_ev {v w : Value} (h : EV v w) : Chain v w := Chain.of_link (by simp [h])

theorem Chain.refl (v : Value) : Chain v v := Chain.of_ev (eqv_refl v)

theorem chain_symm : ∀ (vs : List Value) {v w : Value}, equiv_chain v vs w = true → Chain w v
  | [], v, w, h => Chain.of_link (link_symm (by simpa [equiv_chain] using h))
  | u :: rest, v, w, h => by
    simp only [equiv_chain, Bool.and_eq_true] at h
    exact (chain_symm rest h.2).trans (Chain.of_link (link_symm h.1))

theorem Chain.symm {v w : Value} (h : Chain v w) : Chain w v := by
  obtain ⟨vs, h⟩ := h
  exact chain_symm vs h

open Classical in
/-- The answers `qa` to the assumptions of the propositions of a class, given to all of it, and
`false` to the other questions. -/
noncomputable def classAns (qa : Question → Bool) : Question → Bool
  | .assumption_holds P env p => decide (∃ env2 q, Chain (.PropV p env) (.PropV q env2) ∧
      qa (.assumption_holds P env2 q) = true)
  | .assumption_fails P env p => decide (∃ env2 q, Chain (.PropV p env) (.PropV q env2) ∧
      qa (.assumption_fails P env2 q) = true)
  | _ => false

/-- The answers to the assumptions only, and `false` to the other questions. -/
def guardAns (qa : Question → Bool) : Question → Bool
  | .assumption_holds P env p => qa (.assumption_holds P env p)
  | .assumption_fails P env p => qa (.assumption_fails P env p)
  | _ => false

theorem agree_guardAns (qa : Question → Bool) : AgreeGuard qa (guardAns qa) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Guarded evaluation that returns with some answers to the assumptions returns alike with
answers that hold of more of them. -/
theorem eval_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P true n env e = .Ok v) : eval_with O qa' P true n env e = .Ok v := by
  rw [eval_with_congr (fun _ => agree_guardAns qa)] at h
  rw [eval_with_congr (fun _ => agree_guardAns qa')]
  refine eval_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem apply_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : apply_with O qa P true n f vs = .Ok v) : apply_with O qa' P true n f vs = .Ok v := by
  rw [apply_with_congr' (fun _ => agree_guardAns qa)] at h
  rw [apply_with_congr' (fun _ => agree_guardAns qa')]
  refine apply_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem call_with_guard_mono {qa qa' : Question → Bool}
    (hh : ∀ P env p, qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env p) = true)
    (hf : ∀ P env p, qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env p) = true)
    {P : Program} {n : Int} {f : Id} {tps : List Ty} {tenv : List TypeBinding} {vs : List Value}
    {v : Value} (h : call_with O qa P true n f tps tenv vs = .Ok v) :
    call_with O qa' P true n f tps tenv vs = .Ok v := by
  rw [call_with_congr' (fun _ => agree_guardAns qa)] at h
  rw [call_with_congr' (fun _ => agree_guardAns qa')]
  refine call_with_ok_mono (fun q hq => ?_) h
  cases q <;> simp only [guardAns] at hq ⊢ <;> first | cases hq | exact hh _ _ _ hq | exact hf _ _ _ hq

theorem classAns_respects (hV : RespectsValues O) (qa : Question → Bool) :
    (O.withAnswers (classAns qa)).Respects := by
  cases hV
  constructor <;> try (with_unfolding_all assumption)
  · intro P env p env2 q
    simp only [respects_assumption, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases he : equiv_value (.PropV p env) (.PropV q env2) = true
    · right
      have hc := Chain.of_ev he
      simp only [Oracle.withAnswers, classAns]
      constructor <;> (congr 1; apply propext; constructor) <;>
        rintro ⟨e0, q0, h0, h1⟩
      · exact ⟨e0, q0, hc.symm.trans h0, h1⟩
      · exact ⟨e0, q0, hc.trans h0, h1⟩
      · exact ⟨e0, q0, hc.symm.trans h0, h1⟩
      · exact ⟨e0, q0, hc.trans h0, h1⟩
    · left; simpa using he
  · intros; simp [respects_has_type, Oracle.withAnswers, classAns]

theorem eval_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (env : Env)
    (e : Expr) : eval (O.withAnswers qa) P g n env e = eval_with O qa P g n env e := by
  rw [← eval_with_answer, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (f : Value)
    (vs : List Value) : apply (O.withAnswers qa) P g n f vs = apply_with O qa P g n f vs := by
  rw [← apply_with_answer', Oracle.answer_withAnswers, apply_with_withAnswers]

theorem call_withAnswers_eq (qa : Question → Bool) (P : Program) (g : Bool) (n : Int) (f : Id)
    (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) :
    call (O.withAnswers qa) P g n f tps tenv vs = call_with O qa P g n f tps tenv vs := by
  rw [← call_with_answer', Oracle.answer_withAnswers, call_with_withAnswers]

theorem RR.ok_r {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β} {b : β}
    (h : RR R r s) (e : s = .Ok b) : ∃ a, r = .Ok a ∧ R a b := by
  subst e; cases r <;> simp only [RR] at h
  exact ⟨_, rfl, h⟩

/-- Answers to the assumptions that hold, from left to right, where they hold of a proposition
of the class. -/
def GuardFw (qa qa' : Question → Bool) : Prop :=
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa (.assumption_holds P env p) = true → qa' (.assumption_holds P env2 q) = true) ∧
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa (.assumption_fails P env p) = true → qa' (.assumption_fails P env2 q) = true)

theorem GuardFw.up {qa qa' : Question → Bool} (_ : GuardFw qa qa') :
    (∀ P env p, qa (.assumption_holds P env p) = true →
      classAns qa (.assumption_holds P env p) = true) ∧
    (∀ P env p, qa (.assumption_fails P env p) = true →
      classAns qa (.assumption_fails P env p) = true) :=
  ⟨fun P env p h => by simp only [classAns, decide_eq_true_eq]; exact ⟨env, p, Chain.refl _, h⟩,
    fun P env p h => by simp only [classAns, decide_eq_true_eq]; exact ⟨env, p, Chain.refl _, h⟩⟩

theorem GuardFw.down {qa qa' : Question → Bool} (H : GuardFw qa qa') :
    (∀ P env p, classAns qa (.assumption_holds P env p) = true →
      qa' (.assumption_holds P env p) = true) ∧
    (∀ P env p, classAns qa (.assumption_fails P env p) = true →
      qa' (.assumption_fails P env p) = true) :=
  ⟨fun P env p h => by
    simp only [classAns, decide_eq_true_eq] at h
    obtain ⟨e0, q0, hc, h0⟩ := h
    exact H.1 P e0 q0 env p hc.symm h0,
  fun P env p h => by
    simp only [classAns, decide_eq_true_eq] at h
    obtain ⟨e0, q0, hc, h0⟩ := h
    exact H.2 P e0 q0 env p hc.symm h0⟩

/-- Answers to the assumptions that hold, from right to left, where they hold of a proposition
of the class. -/
def GuardBw (qa qa' : Question → Bool) : Prop :=
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa' (.assumption_holds P env2 q) = true → qa (.assumption_holds P env p) = true) ∧
  (∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa' (.assumption_fails P env2 q) = true → qa (.assumption_fails P env p) = true)

theorem GuardBw.fw {qa qa' : Question → Bool} (H : GuardBw qa qa') : GuardFw qa' qa :=
  ⟨fun P env p env2 q hc h => H.1 P env2 q env p hc.symm h,
    fun P env p env2 q hc h => H.2 P env2 q env p hc.symm h⟩

/-- Answers that agree on the assumptions of propositions of a class. -/
def GuardEq (qa qa' : Question → Bool) : Prop :=
  ∀ P env p env2 q, Chain (.PropV p env) (.PropV q env2) →
    qa (.assumption_holds P env p) = qa' (.assumption_holds P env2 q) ∧
      qa (.assumption_fails P env p) = qa' (.assumption_fails P env2 q)

theorem GuardEq.fw {qa qa' : Question → Bool} (H : GuardEq qa qa') : GuardFw qa qa' :=
  ⟨fun P env p env2 q hc h => (H P env p env2 q hc).1 ▸ h,
    fun P env p env2 q hc h => (H P env p env2 q hc).2 ▸ h⟩

theorem GuardEq.bw {qa qa' : Question → Bool} (H : GuardEq qa qa') : GuardBw qa qa' :=
  ⟨fun P env p env2 q hc h => (H P env p env2 q hc).1.symm ▸ h,
    fun P env p env2 q hc h => (H P env p env2 q hc).2.symm ▸ h⟩

theorem GuardEq.left {qa qa' : Question → Bool} (H : GuardEq qa qa') : GuardFw qa qa :=
  ⟨fun P env p env2 q hc h => by
      rw [(H P env p env2 q hc).1, ← (H P env2 q env2 q (Chain.refl _)).1] at h; exact h,
    fun P env p env2 q hc h => by
      rw [(H P env p env2 q hc).2, ← (H P env2 q env2 q (Chain.refl _)).2] at h; exact h⟩

theorem GuardEq.agree {qa qa' : Question → Bool} (H : GuardEq qa qa') : AgreeGuard qa qa' :=
  ⟨fun P env p => (H P env p env p (Chain.refl _)).1,
    fun P env p => (H P env p env p (Chain.refl _)).2⟩

section
variable {P : Program}

/-- Guarded evaluation of two expressions that match, in environments that give equivalent values
to the variables that the match pairs: where the left one returns with some answers, the right
one returns an equivalent value with answers that hold of more of the classes of assumptions. -/
theorem eval_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (ta tb : List TypeBinding)
    (h : G rho v1 v2 (pair_expr ta tb rho e f)) {v : Value}
    (hv : eval_with O qa P true n (.Env ta v1) e = .Ok v) :
    ∃ w, eval_with O qa' P true n (.Env tb v2) f = .Ok w ∧ EV v w := by
  have h1 := eval_with_guard_mono H.up.1 H.up.2 hv
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa) _ n (Nat.le_refl _)
    e f rho v1 v2 ta tb h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, eval_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

/-- Where the right one returns, the left one returns an equivalent value. -/
theorem eval_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (ta tb : List TypeBinding)
    (h : G rho v1 v2 (pair_expr ta tb rho e f)) {w : Value}
    (hw : eval_with O qa' P true n (.Env tb v2) f = .Ok w) :
    ∃ v, eval_with O qa P true n (.Env ta v1) e = .Ok v ∧ EV v w := by
  have h1 := eval_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa') _ n (Nat.le_refl _)
    e f rho v1 v2 ta tb h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, eval_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

/-- Answers that answer the assumptions of a class alike are their class-wide answers on the
assumptions. -/
theorem GuardFw.agree {qa : Question → Bool} (H : GuardFw qa qa) : AgreeGuard qa (classAns qa) :=
  have key : ∀ x y : Bool, (x = true → y = true) → (y = true → x = true) → x = y := by decide
  ⟨fun P env p => key _ _ (H.up.1 P env p) (H.down.1 P env p),
    fun P env p => key _ _ (H.up.2 P env p) (H.down.2 P env p)⟩

/-- Guarded evaluation of two expressions that match, in environments that give equivalent values
to the variables that the match pairs, with answers that answer the assumptions of a class alike,
gives equivalent results. -/
theorem eval_rr_resp (hV : RespectsValues O) {qa : Question → Bool} (H : GuardFw qa qa)
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (ta tb : List TypeBinding)
    (h : G rho v1 v2 (pair_expr ta tb rho e f)) :
    RR EV (eval_with O qa P true n (.Env ta v1) e) (eval_with O qa P true n (.Env tb v2) f) := by
  have hrr := eval_respects_k (P := P) (gd := true) (classAns_respects hV qa) _ n (Nat.le_refl _)
    e f rho v1 v2 ta tb h
  rw [eval_withAnswers_eq, eval_withAnswers_eq] at hrr
  rwa [eval_with_congr (fun _ => H.agree), eval_with_congr (fun _ => H.agree)]

/-- With answers that agree on the assumptions of a class, guarded evaluation of two expressions
that match gives equivalent results. -/
theorem eval_rr_g (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardEq qa qa')
    (n : Int) {e f : Expr} {rho : List IdPair} {v1 v2 : List Binding} (ta tb : List TypeBinding)
    (h : G rho v1 v2 (pair_expr ta tb rho e f)) :
    RR EV (eval_with O qa P true n (.Env ta v1) e) (eval_with O qa' P true n (.Env tb v2) f) := by
  rw [← eval_with_congr (fun _ => H.agree)]
  exact eval_rr_resp hV H.left n ta tb h

theorem apply_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) {f g : Value} {vs ws : List Value} (hf : EV f g) (hvs : EVs vs ws) {v : Value}
    (hv : apply_with O qa P true n f vs = .Ok v) :
    ∃ w, apply_with O qa' P true n g ws = .Ok w ∧ EV v w := by
  have h1 := apply_with_guard_mono H.up.1 H.up.2 hv
  have hrr := (eqr_iff _ _).1 (apply_respects (P := P) (gd := true) (classAns_respects hV qa) n hf hvs)
  rw [apply_withAnswers_eq, apply_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, apply_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

theorem apply_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) {f g : Value} {vs ws : List Value} (hf : EV f g) (hvs : EVs vs ws) {w : Value}
    (hw : apply_with O qa' P true n g ws = .Ok w) :
    ∃ v, apply_with O qa P true n f vs = .Ok v ∧ EV v w := by
  have h1 := apply_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := (eqr_iff _ _).1 (apply_respects (P := P) (gd := true) (classAns_respects hV qa') n hf hvs)
  rw [apply_withAnswers_eq, apply_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, apply_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

theorem call_fw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardFw qa qa')
    (n : Int) (f : Id) {tps1 tps2 : List Ty} {tenv1 tenv2 : List TypeBinding} {rho ps : List IdPair}
    (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps) {vs ws : List Value}
    (hvs : EVs vs ws) {v : Value} (hv : call_with O qa P true n f tps1 tenv1 vs = .Ok v) :
    ∃ w, call_with O qa' P true n f tps2 tenv2 ws = .Ok w ∧ EV v w := by
  have h1 := call_with_guard_mono H.up.1 H.up.2 hv
  have hrr := (eqr_iff _ _).1
    (call_respects' (P := P) (gd := true) (classAns_respects hV qa) n f ht hvs)
  rw [call_withAnswers_eq, call_withAnswers_eq] at hrr
  obtain ⟨w, hw, hvw⟩ := hrr.ok h1
  exact ⟨w, call_with_guard_mono H.down.1 H.down.2 hw, hvw⟩

theorem call_bw (hV : RespectsValues O) {qa qa' : Question → Bool} (H : GuardBw qa qa')
    (n : Int) (f : Id) {tps1 tps2 : List Ty} {tenv1 tenv2 : List TypeBinding} {rho ps : List IdPair}
    (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps) {vs ws : List Value}
    (hvs : EVs vs ws) {w : Value} (hw : call_with O qa' P true n f tps2 tenv2 ws = .Ok w) :
    ∃ v, call_with O qa P true n f tps1 tenv1 vs = .Ok v ∧ EV v w := by
  have h1 := call_with_guard_mono H.fw.up.1 H.fw.up.2 hw
  have hrr := (eqr_iff _ _).1
    (call_respects' (P := P) (gd := true) (classAns_respects hV qa') n f ht hvs)
  rw [call_withAnswers_eq, call_withAnswers_eq] at hrr
  obtain ⟨v, hv, hvw⟩ := hrr.ok_r h1
  exact ⟨v, call_with_guard_mono H.fw.down.1 H.fw.down.2 hv, hvw⟩

end

/-- Empty environments give no variable a value. -/
theorem rel_nil_any (rho ps : List IdPair) : Rel rho ps [] [] := by
  intro x y qs _ _
  simp [equiv_lookup, unbound]

/-- No pair relates no variable. -/
theorem rel_nil_pairs (v1 v2 : List Binding) : Rel [] [] v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact absurd (hm _ List.mem_cons_self) (by simp)

theorem lookup_none_of_not_bound {tys : List TypeBinding} {x : Id}
    (h : ¬bound tys (.TypeParameter x) = true) : lookup_type tys x = none := by
  cases hl : lookup_type tys x with
  | none => rfl
  | some b => exact absurd (by simp [bound, hl]) h

/-! ## Equivalent questions -/

/-- The types match in their type environments, where the environments give equivalent values
to the variables that the match pairs. -/
def GT (ta tb : List TypeBinding) (v1 v2 : List Binding) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2 (pair_type ta tb rho t u)
def GTs (ta tb : List TypeBinding) (v1 v2 : List Binding) (ts us : List Ty) : Prop :=
  ∃ rho, G rho v1 v2 (pair_types ta tb rho ts us)
def GPs (ta tb : List TypeBinding) (v1 v2 : List Binding) (ps qs : List Param) : Prop :=
  ∃ rho, G rho v1 v2 (pair_params ta tb rho ps qs)
/-- The parameters match, and so do the types under them. -/
def GPT (ta tb : List TypeBinding) (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2
    (join_pairs (pair_params ta tb rho ps qs) (pair_type ta tb (bind_pairs ps qs rho) t u))
/-- The parameters match, and so do the types under them, each parameter bound for the next
ones. -/
def GST (ta tb : List TypeBinding) (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2
    (join_pairs (pair_params ta tb rho ps qs) (pair_type ta tb (bind_pairs_seq ps qs rho) t u))
def GE (ta tb : List TypeBinding) (v1 v2 : List Binding) (e f : Expr) : Prop :=
  ∃ rho, G rho v1 v2 (pair_expr ta tb rho e f)
/-- The types match in their type environments, under some pairing: the shape of a value at a
type reads no variable. -/
def ST (ta tb : List TypeBinding) (t u : Ty) : Prop :=
  ∃ rho ps, pair_type ta tb rho t u = some ps
def STs (ta tb : List TypeBinding) (ts us : List Ty) : Prop :=
  ∃ rho ps, pair_types ta tb rho ts us = some ps

/-- Equivalent questions. -/
def QE : Question → Question → Prop
  | .has_type P (.Env ta v1) v t, .has_type P' (.Env tb v2) w u =>
    P = P' ∧ EV v w ∧ GT ta tb v1 v2 t u
  | .holds P (.Env ta v1) e, .holds P' (.Env tb v2) f => P = P' ∧ GE ta tb v1 v2 e f
  | .invariant_holds P f args tenv v, .invariant_holds P' f' args' tenv' w =>
    P = P' ∧ f = f' ∧ (∃ ps, pair_types tenv tenv' [] args args' = some ps) ∧ EV v w
  | .function_has_type P (.Env ta v1) f from_ to, .function_has_type P' (.Env tb v2) g from' to' =>
    P = P' ∧ EV f g ∧ GTs ta tb v1 v2 from_ from' ∧ GT ta tb v1 v2 to to'
  | .pi_has_type P (.Env ta v1) f ps to, .pi_has_type P' (.Env tb v2) g qs to' =>
    P = P' ∧ EV f g ∧ GPT ta tb v1 v2 ps qs to to'
  | .function_terminates P (.Env ta v1) f from_, .function_terminates P' (.Env tb v2) g from' =>
    P = P' ∧ EV f g ∧ GTs ta tb v1 v2 from_ from'
  | .pi_terminates P (.Env ta v1) f ps, .pi_terminates P' (.Env tb v2) g qs =>
    P = P' ∧ EV f g ∧ GPs ta tb v1 v2 ps qs
  | .sigma_has_type P (.Env ta v1) vs ps to, .sigma_has_type P' (.Env tb v2) ws qs to' =>
    P = P' ∧ EVs vs ws ∧ GST ta tb v1 v2 ps qs to to'
  | .have_types P (.Env ta v1) vs ts, .have_types P' (.Env tb v2) ws us =>
    P = P' ∧ EVs vs ws ∧ GTs ta tb v1 v2 ts us
  | .params_have_types P (.Env ta v1) vs ps, .params_have_types P' (.Env tb v2) ws qs =>
    P = P' ∧ EVs vs ws ∧ GPs ta tb v1 v2 ps qs
  | .all_have_type P (.Env ta v1) vs t, .all_have_type P' (.Env tb v2) ws u =>
    P = P' ∧ EVs vs ws ∧ GT ta tb v1 v2 t u
  | .bag_has_type P (.Env ta v1) xs t, .bag_has_type P' (.Env tb v2) ys u =>
    P = P' ∧ EB xs ys ∧ GT ta tb v1 v2 t u
  | .map_has_type P (.Env ta v1) xs t u, .map_has_type P' (.Env tb v2) ys t' u' =>
    P = P' ∧ EM xs ys ∧ GT ta tb v1 v2 t t' ∧ GT ta tb v1 v2 u u'
  | .prop_holds P (.Env ta v1) e, .prop_holds P' (.Env tb v2) f =>
    P = P' ∧ GE ta tb v1 v2 e f
  | .prop_fails P (.Env ta v1) e, .prop_fails P' (.Env tb v2) f =>
    P = P' ∧ GE ta tb v1 v2 e f
  | .fails P (.Env ta v1) e, .fails P' (.Env tb v2) f => P = P' ∧ GE ta tb v1 v2 e f
  | .ext_equal P a b, .ext_equal P' a' b' => P = P' ∧ EV a a' ∧ EV b b'
  | .assumption_holds P env p, .assumption_holds P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | .assumption_fails P env p, .assumption_fails P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | .has_shape P (.Env ta _) v t, .has_shape P' (.Env tb _) w u =>
    P = P' ∧ EV v w ∧ ST ta tb t u
  | .function_has_shape P (.Env ta _) f ts t, .function_has_shape P' (.Env tb _) g us u =>
    P = P' ∧ EV f g ∧ STs ta tb ts us ∧ ST ta tb t u
  | .have_shapes P (.Env ta _) vs ts, .have_shapes P' (.Env tb _) ws us =>
    P = P' ∧ EVs vs ws ∧ STs ta tb ts us
  | .all_have_shape P (.Env ta _) vs t, .all_have_shape P' (.Env tb _) ws u =>
    P = P' ∧ EVs vs ws ∧ ST ta tb t u
  | .bag_has_shape P (.Env ta _) xs t, .bag_has_shape P' (.Env tb _) ys u =>
    P = P' ∧ EB xs ys ∧ ST ta tb t u
  | .map_has_shape P (.Env ta _) xs t u, .map_has_shape P' (.Env tb _) ys t' u' =>
    P = P' ∧ EM xs ys ∧ ST ta tb t t' ∧ ST ta tb u u'
  | _, _ => False

/-! ## Simulation -/

/-- An order on answers, in one direction or the other. -/
def Imp (d : Bool) (a b : Bool) : Prop :=
  if d then (a = true → b = true) else (b = true → a = true)

/-- The definition of `q` simulates that of `q'`: with answers ordered on equivalent questions,
in the direction `d` on those of polarity `pol` and in the other on the others, the definitions
are ordered in the direction `d`. -/
def Sim (O : Oracle) (pol : Question → Bool) (q q' : Question) : Prop :=
  ∀ (d : Bool) (qa qa' : Question → Bool), GuardEq qa qa' →
    (∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa q) (O.rhsWith qa' q')

open Classical in
/-- The answers of `E`, and those of `g` to the questions that `E` doesn't answer. -/
noncomputable def fillE (E : Question → Bool → Prop) (g : Question → Bool) (r : Question) :
    Bool :=
  if E r true then true else if E r false then false else g r

theorem fillE_agrees {E : Question → Bool → Prop} (hf : Functional E) (g : Question → Bool) :
    ∀ r γ, E r γ → fillE E g r = γ := by
  intro r γ h
  unfold fillE
  cases γ
  · have hn : ¬ E r true := fun h' => Bool.noConfusion (hf _ _ _ h h')
    simp [hn, h]
  · simp [h]

theorem fillE_true {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = false) (h : fillE E g r = true) : E r true := by
  unfold fillE at h
  by_cases h1 : E r true
  · exact h1
  · by_cases h2 : E r false <;> simp [h1, h2, hg] at h

theorem fillE_of_not {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = true) (h : ¬ E r false) : fillE E g r = true := by
  unfold fillE
  by_cases h1 : E r true <;> simp [h1, h, hg]

variable {O : Oracle}

/-! ## Classes of assumptions

Determination reads the definitions with answers that answer the assumptions of the propositions
of a class alike (`SA`), so that guarded evaluation reads them alike in both definitions. -/

/-- Assumptions of propositions of a class. -/
def QA : Question → Question → Prop
  | .assumption_holds P env p, .assumption_holds P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | .assumption_fails P env p, .assumption_fails P' env' q =>
    P = P' ∧ Chain (.PropV p env) (.PropV q env')
  | _, _ => False

/-- The same question, or assumptions of propositions of a class. -/
def SA (r r' : Question) : Prop := r = r' ∨ QA r r'

/-- Whether a question is an assumption. -/
def isAsm : Question → Bool
  | .assumption_holds .. => true
  | .assumption_fails .. => true
  | _ => false

theorem QA.symm {r r' : Question} (h : QA r r') : QA r' r := by
  cases r <;> try exact (h : False).elim
  all_goals cases r' <;> try exact (h : False).elim
  all_goals exact ⟨h.1.symm, h.2.symm⟩

theorem QA.trans {r r' r'' : Question} (h : QA r r') (h' : QA r' r'') : QA r r'' := by
  cases r <;> try exact (h : False).elim
  all_goals cases r' <;> try exact (h : False).elim
  all_goals cases r'' <;> try exact (h' : False).elim
  all_goals exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem QA.isAsm {r r' : Question} (h : QA r r') : isAsm r = true ∧ isAsm r' = true := by
  cases r <;> try exact (h : False).elim
  all_goals cases r' <;> try exact (h : False).elim
  all_goals exact ⟨rfl, rfl⟩

theorem sa_equivalence : Equivalence SA where
  refl _ := .inl rfl
  symm
    | .inl h => .inl h.symm
    | .inr h => .inr h.symm
  trans
    | .inl h, h' => h ▸ h'
    | .inr h, .inl h' => h' ▸ .inr h
    | .inr h, .inr h' => .inr (h.trans h')

theorem QE.qa {r r' : Question} (h : QE r r') (ha : isAsm r = true) : QA r r' := by
  unfold QE at h; split at h <;> first | exact h.elim | exact h | (simp [isAsm] at ha; done)

theorem QE.not_asm {r r' : Question} (h : QE r r') (ha : isAsm r = false) : isAsm r' = false := by
  unfold QE at h; split at h <;> first | exact h.elim | rfl | (simp [isAsm] at ha; done)

theorem imp_of_eq {d a b : Bool} (h : a = b) : Imp d a b := by
  subst h; cases d <;> simp [Imp]

/-- Answers that answer the assumptions of a class alike agree on them with the answers `qa'`,
where they are `qa'` on the assumptions. -/
theorem guardEq_of_resp {qa qa' : Question → Bool} (hr : Respecting SA qa')
    (ha : ∀ r, isAsm r = true → qa r = qa' r) : GuardEq qa qa' := fun P env p env2 q hc =>
  ⟨(ha _ rfl).trans (hr _ _ (.inr ⟨rfl, hc⟩)), (ha _ rfl).trans (hr _ _ (.inr ⟨rfl, hc⟩))⟩

open Classical in
theorem chain_assumption {P : Program} {env env' : Env} {p p' : Expr} {qa : Question → Bool}
    (hc : Chain (.PropV p env) (.PropV p' env'))
    (f : Value → Bool) :
    (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value),
      (equiv_chain (.PropV p env) vs (.PropV q env2) &&
        (decide (eval_with O qa P true fuel env2 q = .Ok v) && f v)) = true) ↔
    (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value),
      (equiv_chain (.PropV p' env') vs (.PropV q env2) &&
        (decide (eval_with O qa P true fuel env2 q = .Ok v) && f v)) = true) := by
  constructor
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.symm.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩
  · rintro ⟨vs, env2, q, fuel, v, hh⟩
    rw [Bool.and_eq_true] at hh
    obtain ⟨ws, hw⟩ := hc.trans ⟨vs, hh.1⟩
    exact ⟨ws, env2, q, fuel, v, by rw [Bool.and_eq_true]; exact ⟨hw, hh.2⟩⟩

/-- Assumptions of propositions of a class have the same definitions. -/
theorem rhs_sa (q q' : Question) (qa : Question → Bool) (h : SA q q') :
    O.rhsWith qa q = O.rhsWith qa q' := by
  rcases h with rfl | h
  · rfl
  cases q <;> try exact (h : False).elim
  all_goals cases q' <;> try exact (h : False).elim
  all_goals obtain ⟨rfl, hc⟩ := h; simp only [Oracle.rhsWith]
  · exact decide_eq_decide.2 (chain_assumption hc _)
  · exact decide_eq_decide.2 (chain_assumption hc _)

open Classical in
/-- The answers `qa'` on the assumptions, and `g` on the other questions. -/
noncomputable def onAsm (qa' g : Question → Bool) (r : Question) : Bool :=
  if isAsm r then qa' r else g r

section
variable (hrhs : ∀ q q' qa, SA q q' → Respecting SA qa → O.rhsWith qa q = O.rhsWith qa q')
include hrhs

/-- Determination with answers that answer the assumptions of a class alike gives equivalent
questions the same answers, where the definition of each question simulates that of an
equivalent one. -/
theorem det_of_sim (hsim : ∀ q q', QE q q' → isAsm q = false → ∃ pol, Sim O pol q q')
    {q : Question} {β : Bool}
    (h : O.DetC SA q β) : ∀ q', QE q q' → O.DetC SA q' β := by
  refine (Oracle.DetC.induct (fun q β => O.DetC SA q β ∧ ∀ q', QE q q' → O.DetC SA q' β) ?_ h).2
  rintro q β ⟨E, ih, hf, hs⟩
  have hc : O.DetC SA q β := Oracle.DetC.closed ⟨E, fun r γ e => (ih r γ e).1, hf, hs⟩
  refine ⟨hc, fun q' hq => ?_⟩
  cases ha : isAsm q
  case true => exact hc.inv hrhs (.inr (hq.qa ha))
  obtain ⟨pol, sim⟩ := hsim q q' hq ha
  have hfun : Functional E := fun r γ γ' e e' => hf r r γ γ' (.inl rfl) e e'
  refine Oracle.DetC.closed ⟨fun r' γ => ∃ r, QE r r' ∧ E r γ,
    fun r' γ ⟨r, hr, e⟩ => (ih r γ e).2 r' hr, fun r1 r2 γ1 γ2 h12 ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ =>
      Oracle.DetC.classFun sa_equivalence hrhs ((ih a γ1 ea).2 r1 ha) h12 ((ih b γ2 eb).2 r2 hb),
    fun qa' hres hqa' => ?_⟩
  -- The answers of `E` on the assumptions are those of `qa'`.
  have hasm : ∀ r γ, isAsm r = true → E r γ → qa' r = γ := fun r γ ha e => by
    refine hqa' r γ ⟨r, ?_, e⟩
    cases r <;> simp only [isAsm, Bool.false_eq_true] at ha <;> exact ⟨rfl, Chain.refl _⟩
  have no_false : ∀ r r', QE r r' → qa' r' = true → ¬ E r false := fun r r' hr h1 h2 => by
    rw [hqa' _ _ ⟨r, hr, h2⟩] at h1; cases h1
  -- The answers `qa'` on the assumptions and those of `E`, filled by polarity, elsewhere.
  have build : ∀ g : Question → Bool, Respecting SA (onAsm qa' (fillE E g)) ∧
      (∀ r γ, E r γ → onAsm qa' (fillE E g) r = γ) ∧ GuardEq (onAsm qa' (fillE E g)) qa' := by
    intro g
    have ha : ∀ r, isAsm r = true → onAsm qa' (fillE E g) r = qa' r := fun r h => by
      simp [onAsm, h]
    refine ⟨fun r r' hr => ?_, fun r γ e => ?_, guardEq_of_resp hres ha⟩
    · rcases hr with rfl | hr
      · rfl
      · rw [ha r hr.isAsm.1, ha r' hr.isAsm.2]; exact hres r r' (.inr hr)
    · cases hr : isAsm r
      · simp only [onAsm, hr]; exact fillE_agrees hfun g r γ e
      · rw [ha r hr]; exact hasm r γ hr e
  have ord : ∀ (d : Bool) (g : Question → Bool), (∀ r r', QE r r' → isAsm r = false →
      Imp (d == pol r) (fillE E g r) (qa' r')) →
      ∀ r r', QE r r' → Imp (d == pol r) (onAsm qa' (fillE E g) r) (qa' r') := by
    intro d g H r r' hr
    cases ha : isAsm r
    · simp only [onAsm, ha]; exact H r r' hr ha
    · simp only [onAsm, ha, ite_true]
      exact imp_of_eq (hres r r' (.inr (hr.qa ha)))
  cases β
  · obtain ⟨_, hag, hG⟩ := build pol
    have H := sim false _ qa' hG (ord false pol fun r r' hr _ => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (false == true) = false from rfl]
      · exact fun h1 => hqa' _ _ ⟨r, hr, fillE_true hp h1⟩
      · exact fun h1 => fillE_of_not hp (no_false r r' hr h1))
    simp only [Imp, Bool.false_eq_true, ite_false] at H
    rw [hs _ (build pol).1 hag] at H
    cases h' : O.rhsWith qa' q'
    · rfl
    · cases H h'
  · obtain ⟨_, hag, hG⟩ := build fun r => !pol r
    have H := sim true _ qa' hG (ord true _ fun r r' hr _ => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (true == false) = false from rfl]
      · exact fun h1 => fillE_of_not (by simp [hp]) (no_false r r' hr h1)
      · exact fun h1 => hqa' _ _ ⟨r, hr, fillE_true (by simp [hp]) h1⟩)
    simp only [Imp, ite_true] at H
    exact H (hs _ (build _).1 hag)

end

end Stainless.Equivalent
