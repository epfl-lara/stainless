# GenC trees in Lean

[Plan](PLAN.md) · [Tail recursion proof](TAILREC.md) · [Tree schema and codec](GenC/Syntax.lean) · [Projection](GenC/Project.lean) · [Semantics](GenC/Semantics.lean) · [Proofs](GenC/Properties.lean)

This Lake package uses the S-expression parser, metadata decoder and signed
arithmetic proofs from [XLang](../xlang). The library requires only Lean and the adjacent XLang package.
The test suite also reads the GenC Scala sources to detect changes. From `proofs/genc` run

```sh
Tests/check.sh
lake exe genc Tests/StructInlining.genc --check-tail-all Tests/TailRecElim.genc
lake exe genc Tests/Scala2IR.genc --run viaCall 5
lake exe genc Tests/IR2C.genc --run viaCall 5
lake exe genc Tests/IR2C.genc /tmp/rewritten.genc
```

The checker validates every changed function using the [tail recursion proof](TAILREC.md).
Both calls to viaCall return 15. The first tree contains a recursive function and the
last contains the loop produced by tail-call elimination. Without an output
path or `--run`, the tool checks the snapshot and prints its phase. The CLI
accepts signed decimal integers and booleans and uses 1024 levels of fuel.

## Recording the pipeline

Build a launcher with `sbt stainless-dotty/stage` at the repository root.
The optional exporter writes one file per phase as each phase finishes.
Choose a fresh directory for each program because phase filenames are reused.
For example, from the repository root run

```sh
out=$(mktemp -d)
./frontends/dotty/target/universal/stage/bin/stainless-dotty \
  --skip-verification --genc --genc-output="$out/example.c" \
  --genc-export-trees="$out/trees" proofs/genc/Tests/Example.scala
```

The example skips verification to exercise code generation in isolation.
Snapshot export also works with the usual verification settings.

| File stem | Scala tree |
| --- | --- |
| Scala2IR | CIR |
| Normalisation | NIR |
| Lifting | LIR |
| Referencing | RIR |
| StructInlining | SIR |
| TailRecElim | TIR |
| IR2C | CAST |

The versioned form is `(stainless-genc 1 PHASE (Prog ...))`. The schema
mirrors [IR.scala](../../core/src/main/scala/stainless/genc/ir/IR.scala)
and [CAST.scala](../../core/src/main/scala/stainless/genc/CAST.scala).
Nodes use Scala constructor names and field order. A singleton is a
zero-argument list such as `(Break)`. Sequences and sets are lists in
iteration order, pairs are two-element lists, options are empty or singleton
lists and Either uses `Left` and `Right`. Strings and identifiers use XLang
metadata quoting. Character payloads are numeric UTF-16 code units. An IR
function or class is defined once in the program lists and referenced by name.
In particular a call does not expand the callee's body. CAST Id is represented
directly by its quoted name.

`GenC.Program` stores the stage, the lossless tree and evidence of lexical
and structural validity. Validation checks sorts and arities, including the
different meanings of `Decl`, `Binding` and `FunType` at IR2C. Source typing,
all Scala constructor preconditions and reference resolution remain assumptions
on the input. Treat snapshots as trusted build artifacts.

`read_write` proves exact tree recovery for all checked programs, including
the spelling of quoted tokens. Comments and whitespace are normalized.
`write_injective` and `observe_roundtrip` give injectivity and preservation
of execution observations through serialization. These theorems concern
the Lean codec. Tests check compatibility with the Scala exporter.

## Executable semantics

`project` converts the checked tree into [a common inductive syntax](GenC/Language.lean)
for the shared fragment. `execute` returns an outcome and the final store.
For example, an IR array argument is a buffer with a base address and length.
The corresponding CAST argument is a struct with `data` pointing to that
buffer and `length` holding its size. [Tests/Arrays.lean](Tests/Arrays.lean)
shows both initial stores.

* Calls have fresh local bindings. Arguments and operands are evaluated
  left to right. Boolean conjunction and disjunction short-circuit.
  Scala2IR permits an implicit result. Later non-void functions require a
  return. Blocks restore the outer bindings while keeping memory updates.
* Loops handle break, continue, early return and backward jumps to enclosing labels. Fuel bounds expression
  nesting, iterations and recursive call depth. Exhaustion is distinct from
  failed assertions, undefined operations and unsupported features.
* The store models scalar locals, addresses, dereferences, explicitly
  initialized arrays, indexing, length, struct construction and field
  reads. Buffers share their backing cells. `store_load` and `store_other`
  prove read-after-write and preservation of other addresses.
* Signed 32-bit arithmetic rejects overflow, division by zero and the
  minimum integer divided by or reduced modulo −1. Quotients truncate
  toward zero. `binary_agrees` relates each successful integer result to
  XLang evaluation.

The model assumes well-typed programs, live pointers, and expressions whose
effects permit this evaluation order in C. Memory is append-only with updates,
without deallocation or a byte-level layout. The executable fragment excludes
globals, indirect calls, manual C bodies, general casts, pointer arithmetic,
VLA initialization, mutable struct fields, class hierarchies, unions, arbitrary jumps,
and widths other than signed int32. Unsupported bodies can be present in
uncalled functions. Projection rejects global declarations and ambiguous
function names. The [tail recursion proofs](TAILREC.md) cover effectful
control flow in a separate parametric semantics and a smaller pure fragment
directly in this interpreter. Formal agreement with emitted C remains open.

## Cross-language tests

From this directory, after staging Stainless, run

```sh
STAINLESS="$PWD/../../frontends/dotty/target/universal/stage/bin/stainless-dotty" Tests/interop.sh
```

This requires a C compiler with undefined-behavior sanitizer support. The
test checks all seven snapshots of the local example, ArrayAlgorithms and
RobotCommands, including manual bodies and tagged unions. It compares C
and header output with and without snapshots, executes the example at every
stage, and checks 35 array observations per stage against XLang. A compiled
C harness checks the same return values and final array contents. These
comparisons are regression tests for the transformations.
