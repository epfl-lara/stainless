# Tail recursion elimination from SIR to TIR

Run the translation validator on the two snapshots exported by Stainless.
From `proofs/genc` the following examples exercise a guarded loop, effects,
a restart across one inner loop and a restart across two inner loops.

```sh
lake exe genc Tests/StructInlining.genc --check-tail-all Tests/TailRecElim.genc
lake exe genc Tests/effects/StructInlining.genc --check-tail-all Tests/effects/TailRecElim.genc
```

## Guarantee for changed functions

[`Control.checkChanges_sound`](GenC/TailRec/Project.lean) applies to each
function pair returned by the command. For any interpretation of ordinary
expressions shared by SIR and TIR, if a call to the source succeeds, the
target can return **the same value and the same final external state**. This
holds for all arguments, initial external states and finite successful
source call depths. The proof allows nondeterministic operations and reasons
about each successful source execution.

The validator reads the **pre-simplification** SIR and the final TIR. It
matches definitions by name and checks globals, classes and signatures.
Identical repeated SIR definitions can coalesce, as in ImageProcessing.
Conflicting definitions fail. Every changed function must project and pass
the structural check. Unchanged bodies need no proof of a rewrite. A
successful check on an unchanged program reports no pairs.

[Control.lean](GenC/TailRec/Control.lean) defines the operational semantics.
An invocation owns its parameters, local variables and temporary cells.
A return discards the private frame. The external state can include heap
cells shared through arrays and references, globals and a log of I/O.
`Ops.eval` interprets the unchanged non-control expressions, including
assignments and calls to helpers. It can modify locals and external state.
Arguments pass this state from left to right. No commutativity or purity
assumption is needed for staging.

[Project.lean](GenC/TailRec/Project.lean) checks the mutable parameter
prologue and converts bindings to a common naming scheme. It checks
identity captures, distinct and fresh staging cells, their types and the
exact left-to-right sequence of writes. Only binding occurrences change,
so fields with the same spelling keep their names. Complementary comparisons
and boolean negation give the same test with opposite polarities. The
projection recognizes the explicit Unit fallback of an infinite loop and
the implicit Unit epilogue of a guarded loop.

The model assumes well-typed, normalized GenC input, immutable parameter
bindings, invariant captures and frame-private storage. Operations must
respect scope and cannot observe the addresses of eliminated locals.
The same operations must have the same interpretation on each side,
including helpers that may themselves be transformed. The projection
rejects unsupported cases such as hidden control inside an operand,
non-identity captures, ambiguous local bindings and references to a
parameter cell whose address could escape.

This is a proof over **projected control flow**. The mapping of the Scala
trees into this language, the interpretation of ordinary operations in
terms of the executable interpreter and the final emission of C remain
outside the general theorem. It gives forward simulation of successful
calls. It makes no assertion about errors, divergence or unvalidated
Scala inputs.

## Correspondence with Scala

| Scala implementation | Lean check and proof |
| --- | --- |
| [TailRecElimPhase.run](../../core/src/main/scala/stainless/genc/phases/TailRecElimPhase.scala) | [`projectChanges`, `checkChanges_sound`](GenC/TailRec/Project.lean) check the phase order and all changed bodies. |
| [TailRecSimpTransformer.recImpl](../../core/src/main/scala/stainless/genc/ir/TailRecSimpTransformer.scala) | [`Run.simplify`](GenC/TailRec/Control.lean) removes dead suffixes and forwards an initialized local immediately returned. [`simplify_correct`](GenC/TailRec/Audit.lean) also covers functions with no loop rewrite. |
| [TailRecTransformer.isTailRecursive and putTailRecursiveUnitCallInReturn](../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala) | [`eligible`, `Run.lower`](GenC/TailRec/Lower.lean) track final positions through blocks and branches. A discarded result can become a restart only in a final Unit position. |
| [FreshNames.reserve](../../core/src/main/scala/stainless/genc/ir/FreshNames.scala) and `replaceBindings` | [`norm`, `prologue`, `staging`](GenC/TailRec/Project.lean) check names and binding uses on the actual trees. |
| `replaceRecursiveCalls` | [`Args.stage`, `runCopies`, `Args.resume`](GenC/TailRec/Lower.lean) prove that all arguments are saved before any parameter is overwritten. |
| `rewriteToALoop` | [`Run.lower`](GenC/TailRec/Lower.lean) simulates the statements. [`correct`](GenC/TailRec/Correct.lean) turns the source call stack into iterations and checks label binding. |
| `guardedLoop` | [`Run.fuse`, `stripContinue`, `guarded_correct`](GenC/TailRec/Guarded.lean) move the base case after a conventional while, keep early exits and remove redundant continues from the recursive branches. |

A direct restart continues the function loop. Across one inner loop Scala
declares a fresh flag initialized to false. A restart sets it and breaks.
The test immediately after the loop continues the outer loop only on that
path. The projection checks all three pieces and represents the private bit
on the break signal. `Run.marked` consumes that signal. An ordinary break
takes the ordinary suffix. Across more loops Scala jumps to a label on
the function loop to avoid a flag test after each loop. `Run.leaveLoop`
propagates the jump and `Iterations.next` checks its destination.

## Additional theorem for the executable interpreter

[`GenC.TailRec.checkSnapshots_sound`](GenC/TailRec/Check.lean) gives a
stronger connection to [`GenC.execute`](GenC/Semantics.lean) on the
smaller fragment of pure, direct self calls with explicit returns, staged
assignments and `Continue`. The original loop form of `accumulate` is
preserved as a regression fixture. The current compiler emits a guarded loop
for that function. The live test also checks the general loop in `rotate`.

```sh
lake exe genc Tests/StructInlining.genc --check-tail Tests/legacy/TailRecElim.genc accumulate
```

For every successful source call and all sufficiently large target fuel
bounds the executable target returns the same value, restores caller
bindings and preserves every memory cell present on entry. Private
allocations may differ. [Inversion.lean](GenC/TailRec/Inversion.lean)
extracts a derivation from the source execution. [Frame.lean](GenC/TailRec/Frame.lean),
[Rewrite.lean](GenC/TailRec/Rewrite.lean) and
[Simulation.lean](GenC/TailRec/Simulation.lean) realize the derivation in
the target interpreter.

## When Scala changes

[ScalaSources.lean](Tests/ScalaSources.lean) fingerprints the phase, both
transformers, fresh-name generation, IR definitions, visitor and common
transformer. The test elaborates it even with a warm Lake cache. Review
the affected rules and fixtures before recording the new hash printed by
the test. The fingerprints detect drift and play no role in the proof.

Run the following from the repository root with the pinned solvers on PATH.

```sh
proofs/genc/Tests/check.sh
sbt -batch 'stainless-core/testOnly stainless.genc.*' stainless-dotty/stage
proofs/genc/Tests/tailrec.sh
sbt -batch 'stainless-dotty/IntegrationTest/testOnly stainless.GenCSuite'
```

[Tests/tailrec.sh](Tests/tailrec.sh) validates fresh exports from all
TailRec benchmarks, the two recursive Global examples, ImageProcessing
and the local fixtures. It checks rewrite counts and runs
[TailEffects.c](Tests/TailEffects.c) with undefined-behavior sanitization.
[Control.lean](Tests/Control.lean) runs the same calls on the SIR and
TIR interpreters and rejects damaged guards, writes, flags and jumps.
[TailRec.lean](Tests/TailRec.lean) checks the executable fragment,
including an interleaved parameter write. Regenerate paired fixtures in
one run with `--genc-export-trees` and inspect both diffs.
