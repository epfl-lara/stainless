/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Canon

/-!
# Evaluation reads only the free variables of an expression

The environments of closures and propositions keep only the bindings of their free variables that
no other binding hides, in the order of their names (`capture`). So what a term captures depends
only on the values that the environment gives its free variables (`Agree.capture_eq`), and two
environments that give the free variables of an expression the same values give it the same
evaluation, value for value (`eval_local`), whatever order they bind them in.
-/

namespace Stainless.Local
open Stainless.Semantics

/-! ## The bindings kept for a predicate on variables -/

/-- The bindings of the variables that satisfy `p`, but those that the bindings before, or `seen`,
hide. -/
def tr (p : Id → Bool) : List Id → List Binding → List Binding
  | _, [] => []
  | seen, .Binding y v :: rest =>
    if p y = true ∧ ¬ mem_id y seen = true then .Binding y v :: tr p (y :: seen) rest
    else tr p (y :: seen) rest

theorem trim_eq (e : Expr) : ∀ (seen : List Id) (l : List Binding),
    trim_vars e seen l = tr (fun z => occurs_free z e) seen l
  | _, [] => by simp [trim_vars, tr]
  | seen, .Binding y v :: rest => by
    simp only [trim_vars, tr, trim_eq e _ rest, dite_eq_ite]

theorem mem_id_cons (z y : Id) (s : List Id) : mem_id z (y :: s) = (decide (z = y) || mem_id z s) := by
  simp [mem_id]

/-- Only the variables that satisfy `p` matter in `seen`. -/
theorem tr_seen {p : Id → Bool} : ∀ {s1 s2 : List Id} (l : List Binding),
    (∀ z, p z = true → mem_id z s1 = mem_id z s2) → tr p s1 l = tr p s2 l
  | _, _, [], _ => rfl
  | s1, s2, .Binding y v :: rest, h => by
    have ih := tr_seen (s1 := y :: s1) (s2 := y :: s2) rest
      (fun z hz => by rw [mem_id_cons, mem_id_cons, h z hz])
    simp only [tr, ih]
    by_cases hy : p y = true
    · rw [h y hy]
    · simp [hy]

/-- Only the variables out of `seen` matter in `p`. -/
theorem tr_pred {p q : Id → Bool} : ∀ {s : List Id} (l : List Binding),
    (∀ z, mem_id z s = false → p z = q z) → tr p s l = tr q s l
  | _, [], _ => rfl
  | s, .Binding y v :: rest, h => by
    have ih := tr_pred (s := y :: s) rest
      (fun z hz => h z (by rw [mem_id_cons] at hz; simp at hz; simp [hz.2]))
    simp only [tr, ih]
    by_cases hy : mem_id y s = true
    · simp [hy]
    · rw [h y (by simpa using hy)]

/-- Keeping the bindings for `p`, then for `q` that implies it, keeps those for `q`. -/
theorem tr_tr {p q : Id → Bool} (hq : ∀ z, q z = true → p z = true) :
    ∀ (s : List Id) (l : List Binding), tr q s (tr p s l) = tr q s l
  | _, [] => rfl
  | s, .Binding y v :: rest => by
    have ih := tr_tr hq (y :: s) rest
    by_cases hk : p y = true ∧ ¬ mem_id y s = true
    · simp only [tr, if_pos hk, ih]
    · simp only [tr, if_neg hk]
      have hq' : ¬ (q y = true ∧ ¬ mem_id y s = true) := fun h => hk ⟨hq y h.1, h.2⟩
      rw [if_neg hq', ← ih]
      refine tr_seen _ fun z hz => ?_
      rw [mem_id_cons]
      by_cases hzy : z = y
      · subst hzy
        by_cases hm : mem_id z s = true
        · simp [hm]
        · exact absurd ⟨hz, hm⟩ hq'
      · simp [hzy]

/-- Environments that keep the same bindings for `p` keep the same for `q` that implies it. -/
theorem tr_mono {p q : Id → Bool} (hq : ∀ z, q z = true → p z = true) {s : List Id}
    {l1 l2 : List Binding} (h : tr p s l1 = tr p s l2) : tr q s l1 = tr q s l2 := by
  rw [← tr_tr hq s l1, h, tr_tr hq]

/-- The bindings kept after a binding. -/
theorem tr_cons (q : Id → Bool) (x : Id) (v : Value) (l : List Binding) :
    tr q [] (.Binding x v :: l) =
      (if q x = true then [.Binding x v] else []) ++ tr (fun z => q z && !decide (z = x)) [] l := by
  have h1 : tr q [x] l = tr (fun z => q z && !decide (z = x)) [x] l :=
    tr_pred l fun z hz => by
      have : z ≠ x := by intro h; subst h; simp [mem_id] at hz
      simp [this]
  have h2 : tr (fun z => q z && !decide (z = x)) [x] l = tr (fun z => q z && !decide (z = x)) [] l :=
    tr_seen l fun z hz => by
      have : z ≠ x := by intro h; subst h; simp at hz
      simp [mem_id, this]
  by_cases hx : q x = true
  · simp [tr, hx, mem_id, h1, h2]
  · simp [tr, hx, h1, h2]

/-- Environments that keep the same bindings for `p` keep the same for `q` after the same
bindings `bs`, where `q` implies `p` out of the variables of `bs`. -/
theorem tr_append {p : Id → Bool} {l1 l2 : List Binding} (h : tr p [] l1 = tr p [] l2) :
    ∀ (bs : List Binding) (q : Id → Bool),
      (∀ z, q z = true → (∀ b ∈ bs, match b with | .Binding x _ => z ≠ x) → p z = true) →
      tr q [] (bs ++ l1) = tr q [] (bs ++ l2)
  | [], q, hq => tr_mono (fun z hz => hq z hz (fun _ hb => nomatch hb)) h
  | .Binding x v :: bs, q, hq => by
    simp only [List.cons_append, tr_cons]
    congr 1
    refine tr_append h bs _ fun z hz hb => hq z (by simp at hz; exact hz.1) ?_
    intro b hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · simp at hz; exact hz.2
    · exact hb b hb'

/-- The bindings kept for `p` give the variables that satisfy it the values that all do. -/
theorem lookup_tr {p : Id → Bool} {x : Id} (hx : p x = true) :
    ∀ (s : List Id), mem_id x s = false → ∀ l : List Binding, lookup_var (tr p s l) x = lookup_var l x
  | _, _, [] => by simp [tr, lookup_var]
  | s, hs, .Binding y v :: l => by
    have ih : x ≠ y → lookup_var (tr p (y :: s) l) x = lookup_var l x :=
      fun hxy => lookup_tr hx (y :: s) (by simp [mem_id, hxy, hs]) l
    simp only [tr]
    split
    · simp only [lookup_var]; split
      · rfl
      · next hxy => exact ih hxy
    · next hy =>
      simp only [lookup_var]
      split
      · next hxy => subst hxy; exact absurd ⟨hx, by simp [hs]⟩ hy
      · next hxy => exact ih hxy

/-! ## Evaluation in environments that agree -/

section
variable {O : Oracle} {P : Program}

theorem eval_int_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval O P n E1 a = eval O P n E2 a) :
    eval_int O P n E1 a = eval_int O P n E2 a := by rw [eval_int, eval_int, h]
theorem eval_bool_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval O P n E1 a = eval O P n E2 a) :
    eval_bool O P n E1 a = eval_bool O P n E2 a := by rw [eval_bool, eval_bool, h]
theorem eval_rm_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval O P n E1 a = eval O P n E2 a) :
    eval_rm O P n E1 a = eval_rm O P n E2 a := by rw [eval_rm, eval_rm, h]
theorem eval_string_congr {n : Int} {E1 E2 : Env} {a : Expr}
    (h : eval O P n E1 a = eval O P n E2 a) :
    eval_string O P n E1 a = eval_string O P n E2 a := by rw [eval_string, eval_string, h]
theorem eval_set_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval O P n E1 a = eval O P n E2 a) :
    eval_set O P n E1 a = eval_set O P n E2 a := by rw [eval_set, eval_set, h]
theorem eval_bag_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval O P n E1 a = eval O P n E2 a) :
    eval_bag O P n E1 a = eval_bag O P n E2 a := by rw [eval_bag, eval_bag, h]

theorem eval_list_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval O P n E1 a = eval O P n E2 a) →
      eval_list O P n E1 es = eval_list O P n E2 es
  | [], _ => by rw [eval_list, eval_list]
  | a :: es, h => by
    rw [eval_list, eval_list, h a List.mem_cons_self,
      eval_list_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_and_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval O P n E1 a = eval O P n E2 a) →
      eval_and O P n E1 es = eval_and O P n E2 es
  | [], _ => by rw [eval_and, eval_and]
  | a :: es, h => by
    rw [eval_and, eval_and, eval_bool_congr (h a List.mem_cons_self),
      eval_and_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_or_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval O P n E1 a = eval O P n E2 a) →
      eval_or O P n E1 es = eval_or O P n E2 es
  | [], _ => by rw [eval_or, eval_or]
  | a :: es, h => by
    rw [eval_or, eval_or, eval_bool_congr (h a List.mem_cons_self),
      eval_or_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_bag_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List BagEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        eval O P n E1 a = eval O P n E2 a ∧ eval O P n E1 b = eval O P n E2 b) →
      eval_bag_entries O P n E1 acc es = eval_bag_entries O P n E2 acc es
  | _, [], _ => by rw [eval_bag_entries, eval_bag_entries]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => eval_bag_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [eval_bag_entries, eval_bag_entries, h1.1, eval_int_congr h1.2]
    simp only [ih]

theorem eval_map_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List MapEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        eval O P n E1 a = eval O P n E2 a ∧ eval O P n E1 b = eval O P n E2 b) →
      eval_map_entries O P n E1 acc es = eval_map_entries O P n E2 acc es
  | _, [], _ => by rw [eval_map_entries, eval_map_entries]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => eval_map_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [eval_map_entries, eval_map_entries, h1.1, h1.2]
    simp only [ih]

theorem construct_congr {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding} (c : Id)
    (tps : List Ty) (vs : List Value) :
    construct O P n (.Env tys v1) c tps vs = construct O P n (.Env tys v2) c tps vs := by
  rw [construct, construct]; simp only [env_types]

theorem occurs_exprs_mem {z : Id} {a : Expr} {es : List Expr} (ha : a ∈ es)
    (h : occurs_free z a = true) : occurs_free_exprs z es = true := by
  induction es with
  | nil => cases ha
  | cons b es ih =>
    rw [occurs_free_exprs]
    rcases List.mem_cons.1 ha with rfl | ha
    · simp [h]
    · simp [ih ha]

theorem occurs_entries_mem {z : Id} {a b : Expr} {es : List ExprPair}
    (ha : ExprPair.ExprPair a b ∈ es) :
    (occurs_free z a = true → occurs_free_entries z es = true) ∧
      (occurs_free z b = true → occurs_free_entries z es = true) := by
  induction es with
  | nil => cases ha
  | cons c es ih =>
    cases c with
    | ExprPair c d =>
    rw [occurs_free_entries]
    rcases List.mem_cons.1 ha with h | ha
    · cases h; exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
    · exact ⟨fun h => by simp [(ih ha).1 h], fun h => by simp [(ih ha).2 h]⟩

/-- Environments agree on `e` when they give its free variables the same values. -/
def Agree (e : Expr) (v1 v2 : List Binding) : Prop :=
  ∀ z, occurs_free z e = true → lookup_var v1 z = lookup_var v2 z

/-- Environments that keep the same bindings for `e` agree on it. -/
theorem Agree.of_trim {e : Expr} {v1 v2 : List Binding} (h : trim_vars e [] v1 = trim_vars e [] v2) :
    Agree e v1 v2 := fun z hz => by
  rw [← lookup_tr (p := fun z => occurs_free z e) hz [] rfl v1,
    ← lookup_tr (p := fun z => occurs_free z e) hz [] rfl v2, ← trim_eq, ← trim_eq, h]

theorem Agree.refl (e : Expr) (v : List Binding) : Agree e v v := fun _ _ => rfl

theorem Agree.symm {e : Expr} {v1 v2 : List Binding} (h : Agree e v1 v2) : Agree e v2 v1 :=
  fun z hz => (h z hz).symm

theorem Agree.trans {e : Expr} {v1 v2 v3 : List Binding} (h1 : Agree e v1 v2)
    (h2 : Agree e v2 v3) : Agree e v1 v3 := fun z hz => (h1 z hz).trans (h2 z hz)

theorem Agree.sub {e a : Expr} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (hs : ∀ z, occurs_free z a = true → occurs_free z e = true) : Agree a v1 v2 :=
  fun z hz => h z (hs z hz)

theorem Agree.bind {e a : Expr} {v1 v2 : List Binding} (h : Agree e v1 v2) (x : Id) (v : Value)
    (hs : ∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) :
    Agree a (.Binding x v :: v1) (.Binding x v :: v2) := fun z hz => by
  show lookup_var (.Binding x v :: v1) z = lookup_var (.Binding x v :: v2) z
  rw [lookup_var, lookup_var]
  split
  · rfl
  · next hzx => exact h z (hs z hz hzx)

/-- What a term captures depends only on the values of its free variables. -/
theorem Agree.capture_eq {e : Expr} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (tys : List TypeBinding) : capture (.Env tys v1) e = capture (.Env tys v2) e := by
  simp only [capture, Stainless.Canon.sort_trim_eq h]

/-- What a term captures gives its free variables the values that the environment does. -/
theorem agree_capture (e : Expr) (tys : List TypeBinding) (v : List Binding) :
    Agree e (env_vars (capture (.Env tys v) e)) v := fun _ hz => by
  simp only [capture, env_vars]; exact Stainless.Canon.lookup_sort_trim hz v

theorem lookup_append_of : ∀ (bs : List Binding) {l1 l2 : List Binding} {z : Id},
    ((∀ b ∈ bs, Stainless.Canon.key b ≠ z) → lookup_var l1 z = lookup_var l2 z) →
      lookup_var (bs ++ l1) z = lookup_var (bs ++ l2) z
  | [], _, _, _, h => h (by simp)
  | .Binding x v :: bs, l1, l2, z, h => by
    show lookup_var (.Binding x v :: (bs ++ l1)) z = lookup_var (.Binding x v :: (bs ++ l2)) z
    rw [lookup_var, lookup_var]
    split
    · rfl
    · next hzx =>
      refine lookup_append_of bs fun hb => h fun b hb' => ?_
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact fun e => hzx e.symm
      · exact hb b hb'

/-- Environments that agree on `e` agree, after the same bindings `bs`, on an expression whose
free variables out of `bs` are free in `e`. -/
theorem Agree.append {e a : Expr} {v1 v2 : List Binding} (h : Agree e v1 v2) (bs : List Binding)
    (hs : ∀ z, occurs_free z a = true → (∀ b ∈ bs, Stainless.Canon.key b ≠ z) → occurs_free z e = true) :
    Agree a (bs ++ v1) (bs ++ v2) := fun z hz =>
  lookup_append_of bs fun hb => h z (hs z hz hb)

/-- Capturing the environment of an expression, then of one whose free variables are free in it,
captures the environment of the latter. -/
theorem capture_capture {e a : Expr} (hs : ∀ z, occurs_free z a = true → occurs_free z e = true)
    (env : Env) : capture (capture env e) a = capture env a := by
  cases env with
  | Env tys v =>
    have h : capture (.Env tys v) e = .Env tys (env_vars (capture (.Env tys v) e)) := by
      simp [capture, env_vars]
    rw [h]
    exact ((agree_capture e tys v).sub hs).capture_eq tys


theorem eval_array_congr {n : Int} {E1 E2 : Env} {a : Expr}
    (h : eval O P n E1 a = eval O P n E2 a) :
    eval_array O P n E1 a = eval_array O P n E2 a := by rw [eval_array, eval_array, h]
theorem eval_index_congr {n : Int} {E1 E2 : Env} {a : Expr}
    (h : eval O P n E1 a = eval O P n E2 a) :
    eval_index O P n E1 a = eval_index O P n E2 a := by rw [eval_index, eval_index, h]

theorem eval_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List ArrayEntry), (∀ i a, ArrayEntry.ArrayEntry i a ∈ es →
        eval O P n E1 a = eval O P n E2 a) →
      eval_entries O P n E1 es = eval_entries O P n E2 es
  | [], _ => by rw [eval_entries, eval_entries]
  | .ArrayEntry i a :: es, h => by
    rw [eval_entries, eval_entries, h i a List.mem_cons_self,
      eval_entries_congr es fun j b hb => h j b (List.mem_cons_of_mem _ hb)]

theorem occurs_array_entries_mem {z : Id} {i : Int} {a : Expr} {es : List ArrayEntry}
    (ha : ArrayEntry.ArrayEntry i a ∈ es) (h : occurs_free z a = true) :
    occurs_free_array_entries z es = true := by
  induction es with
  | nil => cases ha
  | cons c es ih =>
    cases c with
    | ArrayEntry j b =>
    rw [occurs_free_array_entries]
    rcases List.mem_cons.1 ha with hc | ha
    · cases hc; simp [h]
    · simp [ih ha]

theorem append_env_eq : ∀ (bs l : List Binding), append_env bs l = bs ++ l
  | [], _ => rfl
  | b :: bs, l => by simp [append_env, append_env_eq bs l]

/-- Environments agree on the variables that `p` selects when they give them the same values. -/
def AgreeOn (p : Id → Bool) (v1 v2 : List Binding) : Prop :=
  ∀ z, p z = true → lookup_var v1 z = lookup_var v2 z

/-- Evaluation, pattern matching and the cases of a match read only the free variables of the
terms smaller than `s`. -/
def LocalBelow (O : Oracle) (P : Program) (s : Nat) : Prop :=
  (∀ e : Expr, sizeOf e < s → ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding),
    Agree e v1 v2 → eval O P n (.Env tys v1) e = eval O P n (.Env tys v2) e) ∧
  (∀ p : Pattern, sizeOf p < s → ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding)
    (v : Value), AgreeOn (fun z => occurs_free_pattern z p) v1 v2 →
      match_pattern O P n (.Env tys v1) v p = match_pattern O P n (.Env tys v2) v p) ∧
  (∀ ps : List Pattern, sizeOf ps < s → ∀ (n : Int) (tys : List TypeBinding)
    (v1 v2 : List Binding), AgreeOn (fun z => occurs_free_patterns z ps) v1 v2 →
      (∀ vs, match_patterns O P n (.Env tys v1) vs ps = match_patterns O P n (.Env tys v2) vs ps) ∧
      (∀ v, match_any O P n (.Env tys v1) v ps = match_any O P n (.Env tys v2) v ps)) ∧
  (∀ cs : List MatchCase, sizeOf cs < s → ∀ (n : Int) (tys : List TypeBinding)
    (v1 v2 : List Binding) (v : Value) (none : Result Value),
      AgreeOn (fun z => occurs_free_cases z cs) v1 v2 →
      eval_cases O P n (.Env tys v1) v cs none = eval_cases O P n (.Env tys v2) v cs none)

set_option hygiene false in
/-- A side condition of `eval_local`: a size, or that the free variables of a part are free in
the whole. -/
macro "loc_disch" : tactic => `(tactic| first
  | omega
  | (intro z (hz : _ = true); simp [occurs_free, hz]; done)
  | (intro z (hz : _ = true) (hne : _ ≠ _); simp [occurs_free, hz, hne]; done))

set_option maxHeartbeats 8000000 in
/-- Evaluation reads only the free variables of an expression, at all sizes. -/
theorem eval_local_expr (s : Nat) (ih : LocalBelow O P s) : ∀ e : Expr, sizeOf e < s + 1 →
    ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding), Agree e v1 v2 →
      eval O P n (.Env tys v1) e = eval O P n (.Env tys v2) e := by
  intro e hs n tys v1 v2 hag
  have hsub : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval O P n (.Env tys v1) a = eval O P n (.Env tys v2) a :=
    fun a n ha hz => ih.1 a ha n tys v1 v2 (hag.sub hz)
  have hlet : ∀ a x v n, sizeOf a < s →
      (∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) →
      eval O P n (env_bind (.Env tys v1) x v) a = eval O P n (env_bind (.Env tys v2) x v) a :=
    fun a x v n ha hz => ih.1 a ha n tys _ _ (hag.bind x v hz)
  have hletb : ∀ a x v n, sizeOf a < s →
      (∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) →
      eval_bool O P n (env_bind (.Env tys v1) x v) a =
        eval_bool O P n (env_bind (.Env tys v2) x v) a :=
    fun a x v n ha hz => eval_bool_congr (hlet a x v n ha hz)
  have hint : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_int O P n (.Env tys v1) a = eval_int O P n (.Env tys v2) a :=
    fun a n ha hz => eval_int_congr (hsub a n ha hz)
  have hbool : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_bool O P n (.Env tys v1) a = eval_bool O P n (.Env tys v2) a :=
    fun a n ha hz => eval_bool_congr (hsub a n ha hz)
  have hrm : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_rm O P n (.Env tys v1) a = eval_rm O P n (.Env tys v2) a :=
    fun a n ha hz => eval_rm_congr (hsub a n ha hz)
  have hstr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_string O P n (.Env tys v1) a = eval_string O P n (.Env tys v2) a :=
    fun a n ha hz => eval_string_congr (hsub a n ha hz)
  have hset : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_set O P n (.Env tys v1) a = eval_set O P n (.Env tys v2) a :=
    fun a n ha hz => eval_set_congr (hsub a n ha hz)
  have hbag : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_bag O P n (.Env tys v1) a = eval_bag O P n (.Env tys v2) a :=
    fun a n ha hz => eval_bag_congr (hsub a n ha hz)
  have harr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_array O P n (.Env tys v1) a = eval_array O P n (.Env tys v2) a :=
    fun a n ha hz => eval_array_congr (hsub a n ha hz)
  have hidx : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
      eval_index O P n (.Env tys v1) a = eval_index O P n (.Env tys v2) a :=
    fun a n ha hz => eval_index_congr (hsub a n ha hz)
  have hlist : ∀ es n, sizeOf es < s →
      (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
      eval_list O P n (.Env tys v1) es = eval_list O P n (.Env tys v2) es :=
    fun es n hl hz => eval_list_congr es fun a ha =>
      hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
        fun z h => hz z (occurs_exprs_mem ha h)
  have hand : ∀ es n, sizeOf es < s →
      (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
      eval_and O P n (.Env tys v1) es = eval_and O P n (.Env tys v2) es :=
    fun es n hl hz => eval_and_congr es fun a ha =>
      hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
        fun z h => hz z (occurs_exprs_mem ha h)
  have hor : ∀ es n, sizeOf es < s →
      (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
      eval_or O P n (.Env tys v1) es = eval_or O P n (.Env tys v2) es :=
    fun es n hl hz => eval_or_congr es fun a ha =>
      hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
        fun z h => hz z (occurs_exprs_mem ha h)
  have hents : ∀ es n, sizeOf es < s →
      (∀ z, occurs_free_array_entries z es = true → occurs_free z e = true) →
      eval_entries O P n (.Env tys v1) es = eval_entries O P n (.Env tys v2) es :=
    fun es n hl hz => eval_entries_congr es fun i a ha =>
      have hsz := List.sizeOf_lt_of_mem ha
      hsub a n (by rw [ArrayEntry.ArrayEntry.sizeOf_spec] at hsz; omega)
        fun z h => hz z (occurs_array_entries_mem ha h)
  have hbe : ∀ es acc n, sizeOf es < s →
      (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
      eval_bag_entries O P n (.Env tys v1) acc es =
        eval_bag_entries O P n (.Env tys v2) acc es :=
    fun es acc n hl hz => eval_bag_entries_congr acc es fun a b hab =>
      have hsz := List.sizeOf_lt_of_mem hab
      ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
          fun z h => hz z ((occurs_entries_mem hab).1 h),
        hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
          fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
  have hme : ∀ es acc n, sizeOf es < s →
      (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
      eval_map_entries O P n (.Env tys v1) acc es =
        eval_map_entries O P n (.Env tys v2) acc es :=
    fun es acc n hl hz => eval_map_entries_congr acc es fun a b hab =>
      have hsz := List.sizeOf_lt_of_mem hab
      ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
          fun z h => hz z ((occurs_entries_mem hab).1 h),
        hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
          fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
  have hcases : ∀ cs v none n, sizeOf cs < s →
      (∀ z, occurs_free_cases z cs = true → occurs_free z e = true) →
      eval_cases O P n (.Env tys v1) v cs none = eval_cases O P n (.Env tys v2) v cs none :=
    fun cs v none n hc hz => ih.2.2.2 cs hc n tys v1 v2 v none fun z h => hag z (hz z h)
  have hcons : ∀ c tps vs, construct O P n (.Env tys v1) c tps vs =
      construct O P n (.Env tys v2) c tps vs := fun c tps vs => construct_congr c tps vs
  have hcap : capture (.Env tys v1) e = capture (.Env tys v2) e := hag.capture_eq tys
  clear ih
  cases e <;> (try simp at hs) <;> rw [eval, eval] <;>
    (try simp (disch := loc_disch) only [hsub, hlet, hletb, hint, hbool, hrm, hstr, hset, hbag,
      harr, hidx, hlist, hand, hor, hents, hbe, hme, hcases, hcap, hcons, env_types])
  case Variable x =>
    simp only [env_vars]
    rw [hag x (by simp [occurs_free])]

theorem eval_list_local (s : Nat) (ih : LocalBelow O P s) {n : Int} {tys : List TypeBinding}
    {v1 v2 : List Binding} {es : List Expr} (hl : sizeOf es < s)
    (hag : AgreeOn (fun z => occurs_free_exprs z es) v1 v2) :
    eval_list O P n (.Env tys v1) es = eval_list O P n (.Env tys v2) es :=
  eval_list_congr es fun a ha =>
    ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega) n tys v1 v2
      fun z h => hag z (occurs_exprs_mem ha h)

/-- Pattern matching reads only the free variables of a pattern. -/
theorem match_local (s : Nat) (ih : LocalBelow O P s) : ∀ p : Pattern, sizeOf p < s + 1 →
    ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding) (v : Value),
      AgreeOn (fun z => occurs_free_pattern z p) v1 v2 →
      match_pattern O P n (.Env tys v1) v p = match_pattern O P n (.Env tys v2) v p := by
  intro p hs n tys v1 v2 v hag
  cases p with
  | WildcardPattern b => rw [match_pattern, match_pattern]
  | ADTPattern b c subs =>
    simp at hs
    have h := fun vs => (ih.2.2.1 subs (by omega) n tys v1 v2
      fun z hz => hag z (by simp [occurs_free_pattern, hz])).1 vs
    cases v <;> simp only [match_pattern, h]
  | TuplePattern b subs =>
    simp at hs
    have h := fun vs => (ih.2.2.1 subs (by omega) n tys v1 v2
      fun z hz => hag z (by simp [occurs_free_pattern, hz])).1 vs
    cases v <;> simp only [match_pattern, h]
  | LiteralPattern b lit =>
    simp at hs
    have h := ih.1 lit (by omega) n tys v1 v2 fun z hz => hag z (by simp [occurs_free_pattern, hz])
    rw [match_pattern, match_pattern, h]
  | AlternativePattern b subs =>
    simp at hs
    have h := (ih.2.2.1 subs (by omega) n tys v1 v2
      fun z hz => hag z (by simp [occurs_free_pattern, hz])).2 v
    rw [match_pattern, match_pattern, h]
  | RefinementPattern under x pred =>
    simp at hs
    have hu := ih.2.1 under (by omega) n tys v1 v2 v
      fun z hz => hag z (by simp [occurs_free_pattern, hz])
    have hp := ih.1 pred (by omega) n tys (.Binding x v :: v1) (.Binding x v :: v2)
      fun z hz => by
        show lookup_var (.Binding x v :: v1) z = lookup_var (.Binding x v :: v2) z
        rw [lookup_var, lookup_var]
        split
        · rfl
        · next hzx => exact hag z (by simp [occurs_free_pattern, hz, hzx])
    rw [match_pattern, match_pattern, hu]
    simp only [env_bind, eval_bool_congr hp]
  | UnapplyPattern b recs f tps ie ietps g gtps subs =>
    simp at hs
    have hr := eval_list_local s ih (n := n) (tys := tys) (es := recs) (by omega)
      fun z hz => hag z (by simp [occurs_free_pattern, hz])
    have h := fun vs => (ih.2.2.1 subs (by omega) n tys v1 v2
      fun z hz => hag z (by simp [occurs_free_pattern, hz])).1 vs
    rw [match_pattern, match_pattern, hr]; simp only [h, env_types]

/-- Matching a list of patterns reads only their free variables. -/
theorem matches_local (s : Nat) (ih : LocalBelow O P s) : ∀ ps : List Pattern, sizeOf ps < s + 1 →
    ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding),
      AgreeOn (fun z => occurs_free_patterns z ps) v1 v2 →
      (∀ vs, match_patterns O P n (.Env tys v1) vs ps = match_patterns O P n (.Env tys v2) vs ps) ∧
      (∀ v, match_any O P n (.Env tys v1) v ps = match_any O P n (.Env tys v2) v ps) := by
  intro ps hs n tys v1 v2 hag
  cases ps with
  | nil => exact ⟨fun vs => by cases vs <;> simp [match_patterns], fun v => by
      rw [match_any, match_any]⟩
  | cons p rest =>
    simp at hs
    have hp := fun v => ih.2.1 p (by omega) n tys v1 v2 v
      fun z hz => hag z (by simp [occurs_free_patterns, hz])
    have hr := ih.2.2.1 rest (by omega) n tys v1 v2
      fun z hz => hag z (by simp [occurs_free_patterns, hz])
    refine ⟨fun vs => ?_, fun v => ?_⟩
    · cases vs <;> simp only [match_patterns, hp, hr.1]
    · rw [match_any, match_any, hp, hr.2]

/-- The cases of a match read only their free variables. -/
theorem cases_local (s : Nat) (ih : LocalBelow O P s) : ∀ cs : List MatchCase, sizeOf cs < s + 1 →
    ∀ (n : Int) (tys : List TypeBinding) (v1 v2 : List Binding) (v : Value) (none : Result Value),
      AgreeOn (fun z => occurs_free_cases z cs) v1 v2 →
      eval_cases O P n (.Env tys v1) v cs none = eval_cases O P n (.Env tys v2) v cs none := by
  intro cs hs n tys v1 v2 v none hag
  cases cs with
  | nil => rw [eval_cases, eval_cases]
  | cons c rest =>
    obtain ⟨p, g, r⟩ := c
    simp at hs
    have hp := ih.2.1 p (by omega) n tys v1 v2 v
      fun z hz => hag z (by simp [occurs_free_cases, hz])
    have hrest := ih.2.2.2 rest (by omega) n tys v1 v2 v none
      fun z hz => hag z (by simp [occurs_free_cases, hz])
    have hin : ∀ (a : Expr) (bs : List Binding), sizeOf a < s →
        (∀ z, occurs_free z a = true → occurs_free_cases z (.MatchCase p g r :: rest) = true) →
        eval O P n (.Env tys (append_env bs v1)) a = eval O P n (.Env tys (append_env bs v2)) a :=
      fun a bs ha hz => by
        rw [append_env_eq, append_env_eq]
        exact ih.1 a ha n tys _ _ fun z h => lookup_append_of bs fun _ => hag z (hz z h)
    have hr := fun bs => hin r bs (by omega) fun z hz => by simp [occurs_free_cases, hz]
    rw [eval_cases, eval_cases, hp]
    cases g with
    | none => simp only [hr, hrest]
    | some g =>
      simp at hs
      have hg := fun bs => eval_bool_congr (hin g bs (by omega) fun z hz => by
        simp [occurs_free_cases, occurs_free_guard, hz])
      simp only [hr, hg, hrest]

/-- Evaluation, pattern matching and the cases of a match read only free variables. -/
theorem local_below : ∀ s, LocalBelow O P s
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | s + 1 => have ih := local_below s
    ⟨eval_local_expr s ih, match_local s ih, matches_local s ih, cases_local s ih⟩

/-- Two environments that agree on an expression give it the same evaluation. -/
theorem eval_local {e : Expr} {tys : List TypeBinding} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (n : Int) : eval O P n (.Env tys v1) e = eval O P n (.Env tys v2) e :=
  (local_below _).1 e (Nat.lt_succ_self _) n tys v1 v2 h

/-- An expression whose free variables are free in `e` evaluates in what `e` captures of an
environment as it does in the environment. -/
theorem eval_capture {e a : Expr} (hs : ∀ z, occurs_free z a = true → occurs_free z e = true)
    (env : Env) (n : Int) : eval O P n (capture env e) a = eval O P n env a := by
  cases env with
  | Env tys vars =>
    refine eval_local (Agree.sub ?_ hs) n
    exact agree_capture e tys vars

/-- Binding identifiers to values gives bindings of those identifiers. -/
theorem keys_bind_all : ∀ {ids : List Id} {vs : List Value} {bs : List Binding},
    bind_all ids vs = .Ok bs → bs.map Stainless.Canon.key = ids
  | [], [], bs, h => by simp [bind_all] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bind_all] at h
  | _ :: _, [], _, h => by simp [bind_all] at h
  | x :: ids, v :: vs, bs, h => by
    simp only [bind_all] at h
    split at h
    · next bs' hb =>
      simp only [Result.Ok.injEq] at h
      subst h
      simp [Stainless.Canon.key, keys_bind_all hb]
    · cases h
    · cases h

/-- The body of a lambda, run on arguments, evaluates alike in environments that agree on the
lambda. -/
theorem Agree.lambda_body {params : List Param} {body : Expr} {v1 v2 : List Binding}
    (h : Agree (.Lambda params body) v1 v2) {vs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids params) vs = .Ok bs) (tys : List TypeBinding) (n : Int) :
    eval O P n (.Env tys (append_env bs v1)) body =
      eval O P n (.Env tys (append_env bs v2)) body := by
  rw [append_env_eq, append_env_eq]
  refine eval_local (Agree.append h bs ?_) n
  intro z hz hb
  have hk := keys_bind_all hbs
  have hm : mem_id z (param_ids params) = false := by
    cases h : mem_id z (param_ids params) with
    | false => rfl
    | true =>
      rw [Stainless.Canon.mem_id_iff, ← hk, List.mem_map] at h
      obtain ⟨b, hb', hbz⟩ := h
      exact absurd hbz (hb b hb')
  simp [occurs_free, hm, hz]

/-- The body of a lambda, run on arguments, evaluates in what the lambda captures as it does in
the environment. -/
theorem eval_lambda_body {params : List Param} {body : Expr} {vs : List Value} {bs : List Binding}
    (hbs : bind_all (param_ids params) vs = .Ok bs) (env : Env) (n : Int) :
    eval O P n (.Env (env_types (capture env (.Lambda params body)))
        (append_env bs (env_vars (capture env (.Lambda params body))))) body =
      eval O P n (.Env (env_types env) (append_env bs (env_vars env))) body := by
  cases env with
  | Env tys vars =>
    have ht : env_types (capture (.Env tys vars) (.Lambda params body)) = tys := by
      simp [capture, env_types]
    rw [ht]
    exact (agree_capture (.Lambda params body) tys vars).lambda_body hbs tys n

end

end Stainless.Local
