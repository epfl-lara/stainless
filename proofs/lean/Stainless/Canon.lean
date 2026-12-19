/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# What a term captures depends only on the values of its free variables

`capture` keeps the bindings of the free variables of a term that no other binding hides
(`trim_vars`), and puts them in the order of their names (`sort_bindings`). So two environments
that give the free variables of the term the same values, in whatever order they bind them, give
the same captured environment (`sort_trim_eq`): the bindings kept are the same set, one for each
variable, and a list of bindings in the strict order of their names is the only one of its set
(`sorted_eq`).
-/

namespace Stainless.Canon
open Stainless.Semantics

/-- The name of a binding. -/
def key : Binding → Id
  | .Binding x _ => x

theorem slt_irrefl (a : String) : ¬ a < a := Std.lt_irrefl

theorem slt_trans {a b c : String} (h1 : a < b) (h2 : b < c) : a < c := Std.lt_trans h1 h2

theorem slt_of_not {a b : String} (h : ¬ a < b) (hne : a ≠ b) : b < a :=
  Std.lt_of_le_of_ne h (Ne.symm hne)

/-- The bindings are in the strict order of their names. -/
def Sorted (l : List Binding) : Prop := l.Pairwise fun a b => key a < key b

/-! ## Insertion -/

theorem mem_insert {b c : Binding} : ∀ {l : List Binding},
    c ∈ insert_binding b l ↔ c = b ∨ c ∈ l
  | [] => by simp [insert_binding]
  | d :: rest => by
    obtain ⟨x, v⟩ := b
    obtain ⟨y, w⟩ := d
    simp only [insert_binding]
    split
    · simp
    · simp only [List.mem_cons, mem_insert (l := rest)]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]

theorem sorted_insert {b : Binding} : ∀ {l : List Binding}, Sorted l →
    (∀ c ∈ l, key c ≠ key b) → Sorted (insert_binding b l)
  | [], _, _ => by simp [insert_binding, Sorted]
  | d :: rest, hs, hk => by
    obtain ⟨x, v⟩ := b
    obtain ⟨y, w⟩ := d
    simp only [Sorted, List.pairwise_cons] at hs
    simp only [insert_binding]
    split
    · next hlt =>
      simp only [Sorted, List.pairwise_cons, List.mem_cons]
      refine ⟨fun c hc => ?_, hs.1, hs.2⟩
      rcases hc with rfl | hc
      · exact hlt
      · exact slt_trans hlt (hs.1 c hc)
    · next hlt =>
      have hne : x ≠ y := fun h => hk (.Binding y w) List.mem_cons_self (by simp [key, h])
      have hyx : y < x := slt_of_not hlt hne
      simp only [Sorted, List.pairwise_cons]
      refine ⟨fun c hc => ?_, sorted_insert hs.2 fun c hc => hk c (List.mem_cons_of_mem _ hc)⟩
      rcases mem_insert.mp hc with rfl | hc
      · exact hyx
      · exact hs.1 c hc

/-! ## Sorting -/

theorem mem_sort {c : Binding} : ∀ {l : List Binding}, c ∈ sort_bindings l ↔ c ∈ l
  | [] => by simp [sort_bindings]
  | b :: rest => by simp [sort_bindings, mem_insert, mem_sort (l := rest)]

/-- The names of the bindings are distinct. -/
def Distinct (l : List Binding) : Prop := l.Pairwise fun a b => key a ≠ key b

theorem sorted_sort : ∀ {l : List Binding}, Distinct l → Sorted (sort_bindings l)
  | [], _ => by simp [sort_bindings, Sorted]
  | b :: rest, h => by
    simp only [Distinct, List.pairwise_cons] at h
    simp only [sort_bindings]
    exact sorted_insert (sorted_sort h.2) fun c hc => by
      have := h.1 c (mem_sort.mp hc); exact fun e => this e.symm

/-- Lists in the strict order of their names with the same bindings are the same. -/
theorem sorted_eq : ∀ {l1 l2 : List Binding}, Sorted l1 → Sorted l2 → (∀ c, c ∈ l1 ↔ c ∈ l2) →
    l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).2 List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).1 List.mem_cons_self
  | a :: r1, b :: r2, h1, h2, h => by
    simp only [Sorted, List.pairwise_cons] at h1 h2
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).1 List.mem_cons_self) with e | ha
      · exact e
      · rcases List.mem_cons.mp ((h b).2 List.mem_cons_self) with e | hb
        · exact e.symm
        · exact absurd (slt_trans (h2.1 a ha) (h1.1 b hb)) (slt_irrefl _)
    subst hab
    congr 1
    refine sorted_eq h1.2 h2.2 fun c => ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases List.mem_cons.mp ((h c).1 (List.mem_cons_of_mem _ hc)) with e | hc'
      · subst e; exact absurd (h1.1 c hc) (slt_irrefl _)
      · exact hc'
    · rcases List.mem_cons.mp ((h c).2 (List.mem_cons_of_mem _ hc)) with e | hc'
      · subst e; exact absurd (h2.1 c hc) (slt_irrefl _)
      · exact hc'

/-! ## Lookups -/

theorem lookup_ok_mem : ∀ {l : List Binding} {x : Id} {v : Value},
    lookup_var l x = .Ok v → .Binding x v ∈ l
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, v, h => by
    simp only [lookup_var] at h
    split at h
    · next e => cases h; subst e; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_ok_mem h)

theorem lookup_of_mem : ∀ {l : List Binding}, Distinct l → ∀ {x : Id} {v : Value},
    .Binding x v ∈ l → lookup_var l x = .Ok v
  | [], _, _, _, h => by simp at h
  | .Binding y w :: rest, hd, x, v, h => by
    simp only [Distinct, List.pairwise_cons] at hd
    simp only [lookup_var]
    rcases List.mem_cons.mp h with e | h
    · cases e; simp
    · have hne : x ≠ y := fun e => hd.1 _ h (by simp [key, e])
      simp only [hne, dite_false]
      exact lookup_of_mem hd.2 h

theorem lookup_not_mem : ∀ {l : List Binding} {x : Id}, (∀ v, .Binding x v ∉ l) →
    lookup_var l x = .Stuck
  | [], _, _ => by simp [lookup_var]
  | .Binding y w :: rest, x, h => by
    simp only [lookup_var]
    split
    · next e => subst e; exact absurd List.mem_cons_self (h w)
    · exact lookup_not_mem fun v hv => h v (List.mem_cons_of_mem _ hv)

theorem lookup_cases (l : List Binding) (x : Id) :
    (∃ v, lookup_var l x = .Ok v) ∨ lookup_var l x = .Stuck := by
  induction l with
  | nil => simp [lookup_var]
  | cons b rest ih =>
    obtain ⟨y, w⟩ := b
    simp only [lookup_var]
    split
    · exact .inl ⟨w, rfl⟩
    · exact ih

/-- Lists of distinct names with the same bindings give the same lookups. -/
theorem lookup_same {l1 l2 : List Binding} (h1 : Distinct l1) (h2 : Distinct l2)
    (h : ∀ c, c ∈ l1 ↔ c ∈ l2) (x : Id) : lookup_var l1 x = lookup_var l2 x := by
  rcases lookup_cases l1 x with ⟨v, hv⟩ | hs
  · rw [hv, lookup_of_mem h2 ((h _).1 (lookup_ok_mem hv))]
  · rcases lookup_cases l2 x with ⟨v, hv⟩ | hs2
    · rw [lookup_of_mem h1 ((h _).2 (lookup_ok_mem hv)), hv]
    · rw [hs, hs2]

/-! ## The bindings that `trim_vars` keeps -/

theorem mem_id_iff {x : Id} : ∀ {s : List Id}, mem_id x s = true ↔ x ∈ s
  | [] => by simp [mem_id]
  | y :: s => by simp [mem_id, mem_id_iff (s := s)]

/-- The bindings that `trim_vars` keeps are of distinct names, none of them in `seen`. -/
theorem trim_distinct (e : Expr) : ∀ (seen : List Id) (l : List Binding),
    Distinct (trim_vars e seen l) ∧ ∀ c ∈ trim_vars e seen l, key c ∉ seen
  | _, [] => by simp [trim_vars, Distinct]
  | seen, .Binding y v :: rest => by
    have ih := trim_distinct e (y :: seen) rest
    simp only [trim_vars]
    split
    · next h =>
      refine ⟨?_, fun c hc => ?_⟩
      · simp only [Distinct, List.pairwise_cons]
        refine ⟨fun c hc e => ih.2 c hc ?_, ih.1⟩
        obtain ⟨z, w⟩ := c
        simp only [key] at e ⊢
        simp [← e]
      · rcases List.mem_cons.mp hc with rfl | hc
        · simpa [key, mem_id_iff] using h.2
        · exact fun hs => ih.2 c hc (List.mem_cons_of_mem _ hs)
    · exact ⟨ih.1, fun c hc hs => ih.2 c hc (List.mem_cons_of_mem _ hs)⟩

/-- A binding kept by `trim_vars` is that of a free variable, out of `seen`, that the bindings
give that value. -/
theorem mem_trim (e : Expr) : ∀ (seen : List Id) (l : List Binding) (x : Id) (v : Value),
    .Binding x v ∈ trim_vars e seen l ↔
      occurs_free x e = true ∧ x ∉ seen ∧ lookup_var l x = .Ok v
  | _, [], x, v => by simp [trim_vars, lookup_var]
  | seen, .Binding y w :: rest, x, v => by
    have ih := mem_trim e (y :: seen) rest x v
    simp only [trim_vars, lookup_var]
    by_cases hxy : x = y
    · subst hxy
      have hn : .Binding x v ∉ trim_vars e (x :: seen) rest := fun h =>
        (trim_distinct e (x :: seen) rest).2 _ h (by simp [key])
      split
      · next h =>
        simp only [List.mem_cons, Binding.Binding.injEq, true_and, hn, or_false, dite_true]
        constructor
        · rintro rfl; exact ⟨h.1, by simpa [mem_id_iff] using h.2, rfl⟩
        · rintro ⟨-, -, h⟩; cases h; rfl
      · next h =>
        simp only [hn, false_iff, dite_true, Result.Ok.injEq]
        rintro ⟨h1, h2, rfl⟩
        exact h ⟨h1, by simpa [mem_id_iff] using h2⟩
    · simp only [hxy, dite_false]
      have : (x ∉ y :: seen) ↔ x ∉ seen := by simp [hxy]
      split
      · simp only [List.mem_cons, Binding.Binding.injEq, hxy, false_and, false_or, ih, this]
      · simp only [ih, this]

/-- Environments that give the free variables of a term the same values keep the same bindings
for it, in the order of their names. -/
theorem sort_trim_eq {e : Expr} {v1 v2 : List Binding}
    (h : ∀ z, occurs_free z e = true → lookup_var v1 z = lookup_var v2 z) :
    sort_bindings (trim_vars e [] v1) = sort_bindings (trim_vars e [] v2) := by
  refine sorted_eq (sorted_sort (trim_distinct e [] v1).1) (sorted_sort (trim_distinct e [] v2).1)
    fun c => ?_
  obtain ⟨x, v⟩ := c
  simp only [mem_sort, mem_trim]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (h x h1) ▸ h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, (h x h1).symm ▸ h3⟩

/-- What a term captures gives its free variables the values that the environment does. -/
theorem lookup_sort_trim {e : Expr} {x : Id} (hx : occurs_free x e = true) (l : List Binding) :
    lookup_var (sort_bindings (trim_vars e [] l)) x = lookup_var l x := by
  have hd := (trim_distinct e [] l).1
  have hds : Distinct (sort_bindings (trim_vars e [] l)) := by
    have := sorted_sort hd
    exact this.imp fun {a b} (h : key a < key b) (e : key a = key b) =>
      slt_irrefl (key b) (by rw [e] at h; exact h)
  rcases lookup_cases l x with ⟨v, hv⟩ | hs
  · rw [hv]; exact lookup_of_mem hds (mem_sort.mpr ((mem_trim e [] l x v).2 ⟨hx, by simp, hv⟩))
  · rw [hs]
    refine lookup_not_mem fun v hm => ?_
    have := ((mem_trim e [] l x v).1 (mem_sort.mp hm)).2.2
    rw [hs] at this; cases this

end Stainless.Canon
