# Tail recursion elimination from SIR to TIR

The entry point is [`GenC.TailRec.checkSnapshots_sound`](GenC/TailRec/Check.lean).
It is a **translation validation** theorem for one named function in a pair
of snapshots. The check is entirely structural. It does not execute the
function or enumerate inputs.

From `proofs/genc` run

```sh
lake exe genc Tests/StructInlining.genc --check-tail Tests/TailRecElim.genc accumulate
```

## What success guarantees

Suppose both snapshots project successfully and `checkSnapshots` accepts the
pair. For **every** argument list and initial store, if `GenC.execute` returns
a value on SIR with any fuel bound, then for every sufficiently large fuel
bound it returns that same value on TIR. The target restores the caller's
bindings and preserves every memory cell present on entry. Private allocations
can differ. The proof permits different fuel bounds because calls, declarations
and loop iterations consume different amounts of expression depth.

This is a forward implication for successful calls. Termination on all inputs,
equivalence of errors or divergence, the Scala implementation's behavior on
unvalidated inputs, and the later translation to C remain open. The theorem
uses the [projected semantics](GenC/Project.lean). For instance, projection
combines context and ordinary arguments and discards mutability annotations.
The exporter and the correspondence of this projection with Scala are outside
the Lean proof.

### Accepted functions

* Branches can nest and have multiple self-call sites. Each leaf returns a
  pure expression or directly returns a call to the same function.
* Pure expressions include parameter reads, int32, boolean and unit literals,
  signed arithmetic and comparisons, equality and boolean negation. The
  evaluator checks defined arithmetic. No arity limit is built into the proof.
* Each parameter gets a distinct mutable copy. Each recursive call site
  evaluates all next arguments into distinct temporaries before copying them
  into the mutable cells and executing `Continue`. The checker discovers
  the names in the target and checks freshness.
* The checker rejects unsupported shapes, including local statement sequences
  requiring simplification, calls to helpers, effectful arguments, implicit
  Unit returns and tail calls inside nested loops that require `Goto`.
  A rejection can mean either unsupported syntax or an incorrect rewrite.

## Correspondence with Scala

| Scala implementation | Lean definition and obligation |
| --- | --- |
| [TailRecElimPhase.run](../../core/src/main/scala/stainless/genc/phases/TailRecElimPhase.scala) | [`snapshot`, `checkSnapshots`](GenC/TailRec/Check.lean) demand StructInlining (SIR) and TailRecElim (TIR) in order. |
| [TailRecSimpTransformer](../../core/src/main/scala/stainless/genc/ir/TailRecSimpTransformer.scala) | [`source`](GenC/TailRec/Rewrite.lean) matches the actual pre-simplification body. The checker has no assumption that the simplifier is correct. |
| [TailRecTransformer.isTailRecursive](../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala) | [`Body`, `source`](GenC/TailRec/Rewrite.lean) constrain all recursive references to return positions in the admitted syntax. |
| [FreshNames.reserve and apply](../../core/src/main/scala/stainless/genc/ir/FreshNames.scala) | [`Fresh`, `Staging`](GenC/TailRec/Frame.lean) require disjoint live identifiers where capture would affect evaluation. |
| [TailRecTransformer.replaceBindings](../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala) | [`Term.emit`, `Computes.eval_emit`](GenC/TailRec/Rewrite.lean) relate parameter reads to reads of their mutable copies. |
| [TailRecTransformer.replaceRecursiveCalls](../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala) | [`declare_all`, `copy_all`](GenC/TailRec/Frame.lean) and [`run_restart`](GenC/TailRec/Rewrite.lean) preserve the simultaneous update even when arguments are permuted. |
| [TailRecTransformer.rewriteToALoop](../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala) | [`Rewrite.tir`](GenC/TailRec/Rewrite.lean) builds the loop. [`Returns.target_correct`, `compiled_call`](GenC/TailRec/Simulation.lean) realize its iterations in the actual interpreter. |

[`classify_body` and `classify_call`](GenC/TailRec/Inversion.lean) extract a
finite derivation from a successful call, by induction on fuel. This supplies
the premise of [`tailRecElim_correct`](GenC/TailRec/Simulation.lean).
[`preserves_execution`](GenC/TailRec/Inversion.lean) combines both directions
of this argument. [`discover`](GenC/TailRec/Check.lean) proposes a witness.
Its correctness is unnecessary because `matchesDef_sound` proves that the
reconstructed definitions agree with both actual name lookups. This includes
the staging expressions, assignments and jump.

## When Scala changes

1. [ScalaSources.lean](Tests/ScalaSources.lean) records the Lean string hashes of
   the phase, both transformers, fresh-name generation and the shared visitor
   and transformer. The standalone test script rechecks them even with a warm
   Lake cache. A change, including a comment edit, flags the file for review.
   These fingerprints detect drift and have no role as proof assumptions.
2. Inspect the changed method against the table above. Update the certificate
   language, proof or regression cases as appropriate and record the reviewed
   hash printed by the test. A change to an unsupported case can leave the
   proof unchanged.
3. From the repository root run the same checks as CI.

```sh
proofs/genc/Tests/check.sh
sbt -batch stainless-dotty/stage
proofs/genc/Tests/tailrec.sh
```

[Tests/tailrec.sh](Tests/tailrec.sh) checks fresh exports of
[accumulate](Tests/Example.scala) and [rotate](Tests/TailCalls.scala).
The second example takes two recursive branches and reserves a likely
temporary name. The first pair is also compared with the checked-in
snapshots. If the representation legitimately changes, regenerate both
files from the same run with `--genc-export-trees`, inspect their diff and
rerun the checker. [Tests/TailRec.lean](Tests/TailRec.lean) exercises
rejections including writing a parameter before all arguments are saved.
