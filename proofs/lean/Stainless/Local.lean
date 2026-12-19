/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Canon
import Stainless.Guarded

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
variable {O : Oracle} {qa : Question → Bool} {P : Program}

theorem eval_int_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_int_with O qa P true n E1 a = eval_int_with O qa P true n E2 a := by rw [eval_int_with, eval_int_with, h]
theorem eval_bool_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_bool_with O qa P true n E1 a = eval_bool_with O qa P true n E2 a := by rw [eval_bool_with, eval_bool_with, h]
theorem eval_rm_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_rm_with O qa P true n E1 a = eval_rm_with O qa P true n E2 a := by rw [eval_rm_with, eval_rm_with, h]
theorem eval_string_congr {n : Int} {E1 E2 : Env} {a : Expr}
    (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_string_with O qa P true n E1 a = eval_string_with O qa P true n E2 a := by rw [eval_string_with, eval_string_with, h]
theorem eval_set_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_set_with O qa P true n E1 a = eval_set_with O qa P true n E2 a := by rw [eval_set_with, eval_set_with, h]
theorem eval_bag_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_bag_with O qa P true n E1 a = eval_bag_with O qa P true n E2 a := by rw [eval_bag_with, eval_bag_with, h]

theorem eval_list_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) →
      eval_list_with O qa P true n E1 es = eval_list_with O qa P true n E2 es
  | [], _ => by rw [eval_list_with, eval_list_with]
  | a :: es, h => by
    rw [eval_list_with, eval_list_with, h a List.mem_cons_self, eval_list_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_and_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) →
      eval_and_with O qa P true n E1 es = eval_and_with O qa P true n E2 es
  | [], _ => by rw [eval_and_with, eval_and_with]
  | a :: es, h => by
    rw [eval_and_with, eval_and_with, eval_bool_congr (h a List.mem_cons_self), eval_and_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_or_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List Expr), (∀ a ∈ es, eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) →
      eval_or_with O qa P true n E1 es = eval_or_with O qa P true n E2 es
  | [], _ => by rw [eval_or_with, eval_or_with]
  | a :: es, h => by
    rw [eval_or_with, eval_or_with, eval_bool_congr (h a List.mem_cons_self), eval_or_congr es fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem eval_bag_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List BagEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        eval_with O qa P true n E1 a = eval_with O qa P true n E2 a ∧ eval_with O qa P true n E1 b = eval_with O qa P true n E2 b) →
      eval_bag_entries_with O qa P true n E1 acc es = eval_bag_entries_with O qa P true n E2 acc es
  | _, [], _ => by rw [eval_bag_entries_with, eval_bag_entries_with]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => eval_bag_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [eval_bag_entries_with, eval_bag_entries_with, h1.1, eval_int_congr h1.2]
    simp only [ih]

theorem eval_map_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (acc : List MapEntry) (es : List ExprPair),
      (∀ a b, ExprPair.ExprPair a b ∈ es →
        eval_with O qa P true n E1 a = eval_with O qa P true n E2 a ∧ eval_with O qa P true n E1 b = eval_with O qa P true n E2 b) →
      eval_map_entries_with O qa P true n E1 acc es = eval_map_entries_with O qa P true n E2 acc es
  | _, [], _ => by rw [eval_map_entries_with, eval_map_entries_with]
  | acc, .ExprPair a b :: es, h => by
    have h1 := h a b List.mem_cons_self
    have ih := fun acc => eval_map_entries_congr acc es fun c d hc => h c d (List.mem_cons_of_mem _ hc)
    rw [eval_map_entries_with, eval_map_entries_with, h1.1, h1.2]
    simp only [ih]

theorem construct_congr {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding} (c : Id)
    (tps : List Ty) (vs : List Value) :
    construct_with O qa P true n (.Env tys v1) c tps vs = construct_with O qa P true n (.Env tys v2) c tps vs := by
  rw [construct_with, construct_with]; simp only [env_types]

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

/-! ## Arrays and patterns -/

theorem eval_array_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_array_with O qa P true n E1 a = eval_array_with O qa P true n E2 a := by rw [eval_array_with, eval_array_with, h]
theorem eval_index_congr {n : Int} {E1 E2 : Env} {a : Expr} (h : eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) :
    eval_index_with O qa P true n E1 a = eval_index_with O qa P true n E2 a := by rw [eval_index_with, eval_index_with, h]

theorem eval_entries_congr {n : Int} {E1 E2 : Env} :
    ∀ (es : List ArrayEntry), (∀ i a, ArrayEntry.ArrayEntry i a ∈ es →
      eval_with O qa P true n E1 a = eval_with O qa P true n E2 a) →
      eval_entries_with O qa P true n E1 es = eval_entries_with O qa P true n E2 es
  | [], _ => by rw [eval_entries_with, eval_entries_with]
  | .ArrayEntry i a :: es, h => by
    rw [eval_entries_with, eval_entries_with, h i a List.mem_cons_self,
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

/-- The variables that a pattern binds when it matches. -/
def Binds (bs : List Binding) (z : Id) : Prop := ∃ w, Binding.Binding z w ∈ bs

theorem binds_bind_binder {b : Option Id} {v : Value} {bs : List Binding} {z : Id}
    (h : Binds (bind_binder b v bs) z) : (b = some z) ∨ Binds bs z := by
  cases b with
  | none => exact Or.inr h
  | some x =>
    obtain ⟨w, hw⟩ := h
    rcases List.mem_cons.1 hw with hw | hw
    · cases hw; exact Or.inl rfl
    · exact Or.inr ⟨w, hw⟩

theorem mem_binder_ids {b : Option Id} {acc : List Id} {z : Id}
    (h : mem_id z (binder_ids b acc) = true) : b = some z ∨ mem_id z acc = true := by
  cases b with
  | none => exact Or.inr h
  | some x =>
    simp only [binder_ids, mem_id_cons, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · exact Or.inr h

theorem binds_of_binder {b : Option Id} {v : Value} {bs : List Binding} {z : Id} (h : b = some z) :
    Binds (bind_binder b v bs) z := by
  subst h; exact ⟨v, List.mem_cons_self⟩

theorem binds_bind_binder_of {b : Option Id} {v : Value} {bs : List Binding} {z : Id} (h : Binds bs z) :
    Binds (bind_binder b v bs) z := by
  cases b with
  | none => exact h
  | some x => obtain ⟨w, hw⟩ := h; exact ⟨w, List.mem_cons_of_mem _ hw⟩

theorem binds_append {bs cs : List Binding} {z : Id} :
    Binds (append_env bs cs) z ↔ Binds bs z ∨ Binds cs z := by
  have : append_env bs cs = bs ++ cs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [append_env, ih]
  simp only [Binds, this, List.mem_append]
  constructor
  · rintro ⟨w, hw | hw⟩
    · exact Or.inl ⟨w, hw⟩
    · exact Or.inr ⟨w, hw⟩
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · exact ⟨w, Or.inl hw⟩
    · exact ⟨w, Or.inr hw⟩

set_option maxHeartbeats 2000000 in
/-- A pattern that matches binds all the variables it names. -/
theorem pattern_binds_k {n : Int} {E : Env} : ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → ∀ v bs acc z, match_pattern_with O qa P true n E v p = .Ok (some bs) →
      mem_id z (pattern_ids p acc) = true → mem_id z acc = true ∨ Binds bs z) ∧
    (∀ ps : List Pattern, sizeOf ps < k → ∀ vs bs acc z,
      match_patterns_with O qa P true n E vs ps = .Ok (some bs) →
      mem_id z (patterns_ids ps acc) = true → mem_id z acc = true ∨ Binds bs z)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, hps⟩ := pattern_binds_k (n := n) (E := E) k
    have hsub : ∀ (b : Option Id) (v : Value) (subs : List Pattern) (m : Option (List Binding)) bs acc z,
        sizeOf subs < k → (∀ vs, m = some vs → ∀ acc z, mem_id z (patterns_ids subs acc) = true →
          mem_id z acc = true ∨ Binds vs z) →
        add_binder b v m = some bs → mem_id z (binder_ids b (patterns_ids subs acc)) = true →
        mem_id z acc = true ∨ Binds bs z := by
      intro b v subs m bs acc z _ hm hadd hz
      cases m with
      | none => cases hadd
      | some cs =>
        simp only [add_binder, Option.some.injEq] at hadd
        subst hadd
        rcases mem_binder_ids hz with h | h
        · exact Or.inr (binds_of_binder h)
        · rcases hm cs rfl acc z h with h | h
          · exact Or.inl h
          · exact Or.inr (binds_bind_binder_of h)
    have hleaf : ∀ (b : Option Id) (v : Value) bs acc z, some (bind_binder b v []) = some bs →
        mem_id z (binder_ids b acc) = true → mem_id z acc = true ∨ Binds bs z := by
      intro b v bs acc z h hz
      cases h
      rcases mem_binder_ids hz with h | h
      · exact Or.inr (binds_of_binder h)
      · exact Or.inl h
    refine ⟨fun p hk v bs acc z hm hz => ?_, fun ps hk vs bs acc z hm hz => ?_⟩
    · cases p with
      | WildcardPattern b =>
        rw [match_pattern_with.eq_def] at hm
        simp only [Result.Ok.injEq] at hm
        exact hleaf b _ bs acc z hm hz
      | ADTPattern b c subs =>
        simp only [Pattern.ADTPattern.sizeOf_spec] at hk
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        next m hms =>
        simp only [Result.Ok.injEq] at hm
        exact hsub b _ subs m bs acc z (by omega)
          (fun cs hcs acc z h => by subst hcs; exact hps subs (by omega) _ cs acc z hms h) hm hz
      | TuplePattern b subs =>
        simp only [Pattern.TuplePattern.sizeOf_spec] at hk
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        next m hms =>
        simp only [Result.Ok.injEq] at hm
        exact hsub b _ subs m bs acc z (by omega)
          (fun cs hcs acc z h => by subst hcs; exact hps subs (by omega) _ cs acc z hms h) hm hz
      | LiteralPattern b lit =>
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        simp only [Result.Ok.injEq] at hm
        exact hleaf b _ bs acc z hm hz
      | AlternativePattern b subs =>
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        simp only [Result.Ok.injEq] at hm
        exact hleaf b _ bs acc z hm hz
      | RefinementPattern under x pred =>
        simp only [Pattern.RefinementPattern.sizeOf_spec] at hk
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        next m hu =>
        cases m with
        | none => cases hm
        | some cs =>
          simp only at hm
          split at hm <;> try (cases hm; done)
          split at hm <;> try (cases hm; done)
          simp only [Result.Ok.injEq, Option.some.injEq] at hm
          subst hm
          exact hp under (by omega) _ _ acc z hu hz
      | UnapplyPattern b recs f tps ie iet g gt subs =>
        simp only [Pattern.UnapplyPattern.sizeOf_spec] at hk
        rw [match_pattern_with.eq_def] at hm
        simp only at hm
        repeat (split at hm <;> try (cases hm; done))
        all_goals first
          | (next m hms =>
              simp only [Result.Ok.injEq] at hm
              exact hsub b _ subs m bs acc z (by omega)
                (fun cs hcs acc z h => by subst hcs; exact hps subs (by omega) _ cs acc z hms h) hm hz)
          | skip
    · cases ps with
      | nil =>
        rw [match_patterns_with.eq_def] at hm
        simp only at hm
        split at hm <;> cases hm
        exact Or.inl hz
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk
        rw [match_patterns_with.eq_def] at hm
        simp only at hm
        split at hm <;> try (cases hm; done)
        split at hm <;> try (cases hm; done)
        next m hp1 =>
        cases m with
        | none => cases hm
        | some cs =>
          simp only at hm
          split at hm <;> try (cases hm; done)
          next m2 hr =>
          cases m2 with
          | none => cases hm
          | some ds =>
            simp only [Result.Ok.injEq, Option.some.injEq] at hm
            subst hm
            simp only [patterns_ids] at hz
            rcases hp p (by omega) _ cs _ z hp1 hz with h | h
            · rcases hps rest (by omega) _ ds acc z hr h with h | h
              · exact Or.inl h
              · exact Or.inr (binds_append.mpr (Or.inr h))
            · exact Or.inr (binds_append.mpr (Or.inl h))

theorem lookup_append_binds : ∀ (bs : List Binding) {l1 l2 : List Binding} {z : Id}, Binds bs z →
    lookup_var (append_env bs l1) z = lookup_var (append_env bs l2) z
  | [], _, _, _, ⟨_, h⟩ => by cases h
  | .Binding y u :: bs, l1, l2, z, ⟨w, hw⟩ => by
    simp only [append_env, lookup_var]
    split
    · rfl
    · next hzy =>
      rcases List.mem_cons.1 hw with h | h
      · cases h; exact absurd rfl hzy
      · exact lookup_append_binds bs ⟨w, h⟩

theorem lookup_append_out : ∀ (bs : List Binding) {l : List Binding} {z : Id}, ¬ Binds bs z →
    lookup_var (append_env bs l) z = lookup_var l z
  | [], _, _, _ => rfl
  | .Binding y u :: bs, l, z, h => by
    simp only [append_env, lookup_var]
    split
    · next hzy => subst hzy; exact absurd ⟨u, List.mem_cons_self⟩ h
    · exact lookup_append_out bs fun ⟨w, hw⟩ => h ⟨w, List.mem_cons_of_mem _ hw⟩

/-- Environments that agree on a case agree, after the bindings of its pattern, on its right-hand
side and its guard. -/
theorem agree_case {n : Int} {E : Env} {pat : Pattern} {v : Value} {bs : List Binding} {a : Expr}
    {v1 v2 : List Binding} (hm : match_pattern_with O qa P true n E v pat = .Ok (some bs))
    (hag : ∀ z, occurs_free z a = true → mem_id z (pattern_ids pat []) = false →
      lookup_var v1 z = lookup_var v2 z) :
    Agree a (append_env bs v1) (append_env bs v2) := fun z hz => by
  by_cases hb : Binds bs z
  · exact lookup_append_binds bs hb
  · rw [lookup_append_out bs hb, lookup_append_out bs hb]
    refine hag z hz ?_
    cases h : mem_id z (pattern_ids pat [])
    · rfl
    · rcases (pattern_binds_k (sizeOf pat + 1)).1 pat (by omega) v bs [] z hm h with h | h
      · simp [mem_id] at h
      · exact absurd h hb

set_option hygiene false in
macro "pat_disch" : tactic => `(tactic| first
  | omega
  | (intro z (hz : _ = true); apply hag;
     simp [occurs_free_pattern, occurs_free_patterns, hz]; done)
  | (intro z (hz : _ = true) (hne : _ ≠ _); apply hag;
     simp [occurs_free_pattern, occurs_free_patterns, hz, hne]; done))

set_option maxHeartbeats 2000000 in
/-- Environments that agree on the expressions of patterns match them alike, for the patterns
whose expressions are smaller than `s`. -/
theorem patterns_local_k (s : Nat) {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}
    (ih : ∀ a : Expr, sizeOf a < s → ∀ w1 w2, Agree a w1 w2 →
      eval_with O qa P true n (.Env tys w1) a = eval_with O qa P true n (.Env tys w2) a) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s →
      (∀ z, occurs_free_pattern z p = true → lookup_var v1 z = lookup_var v2 z) → ∀ v,
      match_pattern_with O qa P true n (.Env tys v1) v p = match_pattern_with O qa P true n (.Env tys v2) v p) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s →
      (∀ z, occurs_free_patterns z ps = true → lookup_var v1 z = lookup_var v2 z) → ∀ v,
      match_any_with O qa P true n (.Env tys v1) v ps = match_any_with O qa P true n (.Env tys v2) v ps) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s →
      (∀ z, occurs_free_patterns z ps = true → lookup_var v1 z = lookup_var v2 z) → ∀ vs,
      match_patterns_with O qa P true n (.Env tys v1) vs ps = match_patterns_with O qa P true n (.Env tys v2) vs ps)
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := patterns_local_k s (v1 := v1) (v2 := v2) ih k
    refine ⟨fun p hk hs hag v => ?_, fun ps hk hs hag v => ?_, fun ps hk hs hag vs => ?_⟩
    · have hsub : ∀ a, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free_pattern z p = true) →
          eval_with O qa P true n (.Env tys v1) a = eval_with O qa P true n (.Env tys v2) a :=
        fun a ha hz => ih a ha _ _ fun z h => hag z (hz z h)
      have hlet : ∀ a x w, sizeOf a < s →
          (∀ z, occurs_free z a = true → z ≠ x → occurs_free_pattern z p = true) →
          eval_bool_with O qa P true n (env_bind (.Env tys v1) x w) a =
            eval_bool_with O qa P true n (env_bind (.Env tys v2) x w) a :=
        fun a x w ha hz => eval_bool_congr (ih a ha _ _ fun z h => by
          show lookup_var (.Binding x w :: v1) z = lookup_var (.Binding x w :: v2) z
          rw [lookup_var, lookup_var]
          split
          · rfl
          · next hzx => exact hag z (hz z h hzx))
      have hlist : ∀ es, sizeOf es < s → (∀ z, occurs_free_exprs z es = true → occurs_free_pattern z p = true) →
          eval_list_with O qa P true n (.Env tys v1) es = eval_list_with O qa P true n (.Env tys v2) es :=
        fun es hl hz => eval_list_congr es fun a hm =>
          hsub a (by have := List.sizeOf_lt_of_mem hm; omega) fun z h => hz z (occurs_exprs_mem hm h)
      have hsubs : ∀ subs : List Pattern,
          (∀ z, occurs_free_patterns z subs = true → occurs_free_pattern z p = true) →
          ∀ z, occurs_free_patterns z subs = true → lookup_var v1 z = lookup_var v2 z :=
        fun subs h z hz => hag z (h z hz)
      cases p with
      | WildcardPattern b => rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
      | ADTPattern b c subs =>
        simp only [Pattern.ADTPattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        dsimp only
        split <;> try rfl
        simp only [hps subs (by omega) (by omega) (hsubs subs fun z h => by simp [occurs_free_pattern, h])]
      | TuplePattern b subs =>
        simp only [Pattern.TuplePattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        dsimp only
        split <;> try rfl
        simp only [hps subs (by omega) (by omega) (hsubs subs fun z h => by simp [occurs_free_pattern, h])]
      | LiteralPattern b lit =>
        simp only [Pattern.LiteralPattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        simp only [hsub lit (by omega) fun z h => by simp [occurs_free_pattern, h]]
      | AlternativePattern b subs =>
        simp only [Pattern.AlternativePattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        dsimp only
        rw [ha subs (by omega) (by omega) (hsubs subs fun z h => by simp [occurs_free_pattern, h])]
      | RefinementPattern under x pred =>
        simp only [Pattern.RefinementPattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        simp only [hp under (by omega) (by omega) (fun z h => hag z (by simp [occurs_free_pattern, h])),
          hlet pred x v (by omega) fun z h hne => by simp [occurs_free_pattern, h, hne]]
      | UnapplyPattern b recs f tps ie iet g gt subs =>
        simp only [Pattern.UnapplyPattern.sizeOf_spec] at hk hs
        rw [match_pattern_with.eq_def, match_pattern_with.eq_def]
        simp only [hlist recs (by omega) (fun z h => by simp [occurs_free_pattern, h]),
          hps subs (by omega) (by omega) (hsubs subs fun z h => by simp [occurs_free_pattern, h]),
          env_types]
    · cases ps with
      | nil => rw [match_any_with, match_any_with]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any_with, match_any_with,
          hp p (by omega) (by omega) (fun z h => hag z (by simp [occurs_free_patterns, h])) v,
          ha rest (by omega) (by omega) (fun z h => hag z (by simp [occurs_free_patterns, h])) v]
    · cases ps with
      | nil => rw [match_patterns_with.eq_def, match_patterns_with.eq_def]
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns_with.eq_def, match_patterns_with.eq_def]
        simp only [hp p (by omega) (by omega) (fun z h => hag z (by simp [occurs_free_patterns, h])),
          hps rest (by omega) (by omega) (fun z h => hag z (by simp [occurs_free_patterns, h]))]

theorem cases_local (s : Nat) {n : Int} {tys : List TypeBinding} {v1 v2 : List Binding}
    (ih : ∀ a : Expr, sizeOf a < s → ∀ w1 w2, Agree a w1 w2 →
      eval_with O qa P true n (.Env tys w1) a = eval_with O qa P true n (.Env tys w2) a)
    (none : Result Value) :
    ∀ (cs : List MatchCase), sizeOf cs < s →
      (∀ z, occurs_free_cases z cs = true → lookup_var v1 z = lookup_var v2 z) → ∀ v,
      eval_cases_with O qa P true n (.Env tys v1) v cs none =
        eval_cases_with O qa P true n (.Env tys v2) v cs none
  | [], _, _, v => by rw [eval_cases_with, eval_cases_with]
  | .MatchCase pat gd rhs :: rest, hs, hag, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    have hpat := (patterns_local_k s ih (sizeOf pat + 1)).1 pat (by omega) (by omega)
      (fun z h => hag z (by simp [occurs_free_cases, h])) v
    have hrest := cases_local s ih none rest (by omega)
      (fun z h => hag z (by simp [occurs_free_cases, h])) v
    rw [eval_cases_with, eval_cases_with, hpat, hrest]
    split
    · next m hm =>
      cases m with
      | none => rfl
      | some bs =>
        simp only
        have hr : eval_with O qa P true n (.Env tys (append_env bs v1)) rhs =
            eval_with O qa P true n (.Env tys (append_env bs v2)) rhs :=
          ih rhs (by omega) _ _ (agree_case hm fun z hz hn =>
            hag z (by simp [occurs_free_cases, hz, hn]))
        cases gd with
        | none => simp only [hr]
        | some g =>
          simp only [Option.some.sizeOf_spec] at hs
          have hg : eval_with O qa P true n (.Env tys (append_env bs v1)) g =
              eval_with O qa P true n (.Env tys (append_env bs v2)) g :=
            ih g (by omega) _ _ (agree_case hm fun z hz hn =>
              hag z (by simp [occurs_free_cases, occurs_free_guard, hz, hn]))
          simp only [eval_bool_congr hg, hr]
    · rfl
    · rfl

set_option hygiene false in
/-- A side condition of `eval_local`: a size, or that the free variables of a part are free in
the whole. -/
macro "loc_disch" : tactic => `(tactic| first
  | omega
  | (intro z (hz : _ = true); simp [occurs_free, hz]; done)
  | (intro z (hz : _ = true) (hne : _ ≠ _); simp [occurs_free, hz, hne]; done))

set_option maxHeartbeats 8000000 in
/-- Evaluation in environments that agree on an expression. -/
theorem eval_with_local_all : ∀ s : Nat, ∀ e : Expr, sizeOf e < s → ∀ (n : Int) (tys : List TypeBinding)
    (v1 v2 : List Binding), Agree e v1 v2 →
      eval_with O qa P true n (.Env tys v1) e = eval_with O qa P true n (.Env tys v2) e := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs n tys v1 v2 hag
    have hsub : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_with O qa P true n (.Env tys v1) a = eval_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => ih a ha n tys v1 v2 (hag.sub hz)
    have hlet : ∀ a x v n, sizeOf a < s →
        (∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) →
        eval_with O qa P true n (env_bind (.Env tys v1) x v) a = eval_with O qa P true n (env_bind (.Env tys v2) x v) a :=
      fun a x v n ha hz => ih a ha n tys _ _ (hag.bind x v hz)
    have hint : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_int_with O qa P true n (.Env tys v1) a = eval_int_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_int_congr (hsub a n ha hz)
    have hbool : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_bool_with O qa P true n (.Env tys v1) a = eval_bool_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_bool_congr (hsub a n ha hz)
    have hrm : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_rm_with O qa P true n (.Env tys v1) a = eval_rm_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_rm_congr (hsub a n ha hz)
    have hstr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_string_with O qa P true n (.Env tys v1) a = eval_string_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_string_congr (hsub a n ha hz)
    have hset : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_set_with O qa P true n (.Env tys v1) a = eval_set_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_set_congr (hsub a n ha hz)
    have hbag : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_bag_with O qa P true n (.Env tys v1) a = eval_bag_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_bag_congr (hsub a n ha hz)
    have hlist : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        eval_list_with O qa P true n (.Env tys v1) es = eval_list_with O qa P true n (.Env tys v2) es :=
      fun es n hl hz => eval_list_congr es fun a ha =>
        hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
          fun z h => hz z (occurs_exprs_mem ha h)
    have hand : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        eval_and_with O qa P true n (.Env tys v1) es = eval_and_with O qa P true n (.Env tys v2) es :=
      fun es n hl hz => eval_and_congr es fun a ha =>
        hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
          fun z h => hz z (occurs_exprs_mem ha h)
    have hor : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_exprs z es = true → occurs_free z e = true) →
        eval_or_with O qa P true n (.Env tys v1) es = eval_or_with O qa P true n (.Env tys v2) es :=
      fun es n hl hz => eval_or_congr es fun a ha =>
        hsub a n (by have := List.sizeOf_lt_of_mem ha; omega)
          fun z h => hz z (occurs_exprs_mem ha h)
    have hbe : ∀ es acc n, sizeOf es < s →
        (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
        eval_bag_entries_with O qa P true n (.Env tys v1) acc es =
          eval_bag_entries_with O qa P true n (.Env tys v2) acc es :=
      fun es acc n hl hz => eval_bag_entries_congr acc es fun a b hab =>
        have hsz := List.sizeOf_lt_of_mem hab
        ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
            fun z h => hz z ((occurs_entries_mem hab).1 h),
          hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
            fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
    have hme : ∀ es acc n, sizeOf es < s →
        (∀ z, occurs_free_entries z es = true → occurs_free z e = true) →
        eval_map_entries_with O qa P true n (.Env tys v1) acc es =
          eval_map_entries_with O qa P true n (.Env tys v2) acc es :=
      fun es acc n hl hz => eval_map_entries_congr acc es fun a b hab =>
        have hsz := List.sizeOf_lt_of_mem hab
        ⟨hsub a n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
            fun z h => hz z ((occurs_entries_mem hab).1 h),
          hsub b n (by rw [ExprPair.ExprPair.sizeOf_spec] at hsz; omega)
            fun z h => hz z ((occurs_entries_mem hab).2 h)⟩
    have hcons : ∀ c tps vs, construct_with O qa P true n (.Env tys v1) c tps vs =
        construct_with O qa P true n (.Env tys v2) c tps vs := fun c tps vs => construct_congr c tps vs
    have hblet : ∀ a x v n, sizeOf a < s →
        (∀ z, occurs_free z a = true → z ≠ x → occurs_free z e = true) →
        eval_bool_with O qa P true n (env_bind (.Env tys v1) x v) a =
          eval_bool_with O qa P true n (env_bind (.Env tys v2) x v) a :=
      fun a x v n ha hz => eval_bool_congr (hlet a x v n ha hz)
    have harr : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_array_with O qa P true n (.Env tys v1) a = eval_array_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_array_congr (hsub a n ha hz)
    have hidx : ∀ a n, sizeOf a < s → (∀ z, occurs_free z a = true → occurs_free z e = true) →
        eval_index_with O qa P true n (.Env tys v1) a = eval_index_with O qa P true n (.Env tys v2) a :=
      fun a n ha hz => eval_index_congr (hsub a n ha hz)
    have hent : ∀ es n, sizeOf es < s →
        (∀ z, occurs_free_array_entries z es = true → occurs_free z e = true) →
        eval_entries_with O qa P true n (.Env tys v1) es = eval_entries_with O qa P true n (.Env tys v2) es :=
      fun es n hl hz => eval_entries_congr es fun i a hm =>
        hsub a n (by
            have := List.sizeOf_lt_of_mem hm
            simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this; omega)
          fun z h => hz z (occurs_array_entries_mem hm h)
    have hcs : ∀ cs none v n, sizeOf cs < s →
        (∀ z, occurs_free_cases z cs = true → occurs_free z e = true) →
        eval_cases_with O qa P true n (.Env tys v1) v cs none =
          eval_cases_with O qa P true n (.Env tys v2) v cs none :=
      fun cs none v n hl hz => cases_local s (fun a ha w1 w2 h => ih a ha n tys w1 w2 h) none cs hl
        (fun z h => hag z (hz z h)) v
    have hcap : capture (.Env tys v1) e = capture (.Env tys v2) e := hag.capture_eq tys
    clear ih
    cases e <;> (try simp at hs) <;> rw [eval_with, eval_with] <;>
      (try simp (disch := loc_disch) only [hsub, hlet, hint, hbool, hrm, hstr, hset, hbag, hlist,
        hand, hor, hbe, hme, hcap, hcons, hblet, harr, hidx, hent, hcs, env_types])
    case Variable x =>
      simp only [env_vars]
      rw [hag x (by simp [occurs_free])]
    case PropAssume p b =>
      rw [(hag.sub (fun z hz => by simp [occurs_free, hz])).capture_eq tys]

/-- Two environments that keep the same bindings for an expression give it the same evaluation,
with any answers. -/
theorem eval_with_local {e : Expr} {tys : List TypeBinding} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (n : Int) : eval_with O qa P true n (.Env tys v1) e = eval_with O qa P true n (.Env tys v2) e :=
  eval_with_local_all _ e (Nat.lt_succ_self _) n tys v1 v2 h

/-- Two environments that keep the same bindings for an expression give it the same evaluation. -/
theorem eval_local {e : Expr} {tys : List TypeBinding} {v1 v2 : List Binding} (h : Agree e v1 v2)
    (n : Int) : eval O P true n (.Env tys v1) e = eval O P true n (.Env tys v2) e := by
  rw [← eval_with_answer, ← eval_with_answer]; exact eval_with_local h n

/-- An expression whose free variables are free in `e` evaluates in what `e` captures of an
environment as it does in the environment, with any answers. -/
theorem eval_with_capture {e a : Expr} (hs : ∀ z, occurs_free z a = true → occurs_free z e = true)
    (env : Env) (n : Int) : eval_with O qa P true n (capture env e) a = eval_with O qa P true n env a := by
  cases env with
  | Env tys vars =>
    refine eval_with_local (Agree.sub ?_ hs) n
    exact agree_capture e tys vars

/-- An expression whose free variables are free in `e` evaluates in what `e` captures of an
environment as it does in the environment. -/
theorem eval_capture {e a : Expr} (hs : ∀ z, occurs_free z a = true → occurs_free z e = true)
    (env : Env) (n : Int) : eval O P true n (capture env e) a = eval O P true n env a := by
  rw [← eval_with_answer, ← eval_with_answer]; exact eval_with_capture hs env n

/-- A closure's body evaluates in the environment the closure captured, after the bindings of
its parameters, as in the whole environment after them. -/
theorem eval_lambda_body (O : Oracle) (P : Program) (env : Env) (params : List Param) (body : Expr)
    {bs : List Binding} (hbs : ∀ z, mem_id z (param_ids params) = true → Binds bs z) (n : Int) :
    eval O P true n (.Env (env_types (capture env (.Lambda params body)))
        (append_env bs (env_vars (capture env (.Lambda params body))))) body =
      eval O P true n (.Env (env_types env) (append_env bs (env_vars env))) body := by
  cases env with
  | Env tys v =>
    have ht : env_types (capture (.Env tys v) (.Lambda params body)) = tys := by simp [capture, env_types]
    rw [ht]
    refine eval_local (fun z hz => ?_) n
    by_cases hb : Binds bs z
    · exact lookup_append_binds bs hb
    · rw [lookup_append_out bs hb, lookup_append_out bs hb]
      have hm : mem_id z (param_ids params) = false := by
        cases h : mem_id z (param_ids params)
        · rfl
        · exact absurd (hbs z h) hb
      exact agree_capture (.Lambda params body) tys v z (by simp [occurs_free, hz, hm])
end

end Stainless.Local
