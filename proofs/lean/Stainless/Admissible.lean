/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Founded

/-!
# Admissible closures

Inox's semantics, which Stainless's extends, leaves to its users which closures are values of
function types (`admits`, see Admissible programs in Inox's `semantics.md`): a closure whose
behaviour hangs on a proposition that holds exactly when it fails has a function type in no fixed
point of the questions, and, function types being contravariant, it would leave undetermined the
types of the closures that take it.

What the proofs assume of the admissible closures of a program (`admissible`: those that `admits`
accepts, and those whose body is a literal or an error) is that the questions of their types are
grounded (`Oracle.Grounded`): their definitions read only questions whose definitions read only
questions, and so on, down to questions that read none. A grounded question is determined
(`Oracle.Grounded.wf`). This is the hypothesis of the typing rules that need the types of
closures to be determined (`Ground.wf` in `Typing/Arrows.lean`).
-/

namespace Stainless.Semantics

variable {O : Oracle}

/-- Answers that agree on the questions of `S`. -/
def AgreeOn (S : Question → Prop) (qa qa' : Question → Bool) : Prop := ∀ q, S q → qa q = qa' q

/-- The definition of `q` reads only the questions of `S`: answers that agree on them give it the
same value. -/
def Oracle.Reads (O : Oracle) (q : Question) (S : Question → Prop) : Prop :=
  ∀ qa qa', AgreeOn S qa qa' → O.rhsWith qa q = O.rhsWith qa' q

/-- A question whose definition reads only grounded questions. The relation is inductive, so the
reads are well-founded: no chain of reads leads back to a question, nor down forever. -/
inductive Oracle.Grounded (O : Oracle) : Question → Prop
  | intro {q : Question} (S : Question → Prop) (hr : O.Reads q S)
      (hs : ∀ q', S q' → O.Grounded q') : O.Grounded q

/-- A question whose definition reads nothing is grounded. -/
theorem Oracle.Grounded.leaf {q : Question} (h : ∀ qa qa', O.rhsWith qa q = O.rhsWith qa' q) :
    O.Grounded q :=
  .intro (fun _ => False) (fun qa qa' _ => h qa qa') (fun _ h => h.elim)

/-- A grounded question is determined: the questions that it reads are, by induction, and the
answers consistent with determination agree on them. -/
theorem Oracle.Grounded.wf {q : Question} (h : O.Grounded q) : O.WF q := by
  induction h with
  | @intro q S hr _ ih =>
    refine ⟨O.rhsWith O.detAnswer q, Oracle.Det.step fun qa hqa => hr qa O.detAnswer fun q' hq' => ?_⟩
    obtain ⟨β, hβ⟩ := ih q' hq'
    rw [hqa q' β hβ, Oracle.detAnswer_eq hβ]

/-- The properties that the proofs assume of the admissible closures of `P`: they are of
well-typed code, by the typing `WT` (admissible programs type check, with the types erased of
their refinements), and the questions of their types and shapes are grounded, for the types
without refinements. -/
structure Oracle.Admissible (O : Oracle) (WT : Program → Value → Prop) (P : Program) : Prop where
  typed : ∀ t v, admissible O P t v = true → WT P v
  has_type : ∀ env v t, erase t = t → admissible O P t v = true → O.Grounded (.has_type P env v t)
  has_shape : ∀ env v t, erase t = t → admissible O P t v = true →
    O.Grounded (.has_shape P env v t)

end Stainless.Semantics
