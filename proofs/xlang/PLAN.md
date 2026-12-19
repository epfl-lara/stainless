# XLang in Lean

The input is the [version 1 snapshot](../../docs/XLang.md) of the Scala frontend
callback, before preprocessing, filtering or lowering. The goal is to reason about
the transformations between that program and the final Stainless and GenC trees.
The syntax and executable interpreter should build with Lean alone. Only agreement
proofs need to import the [existing semantics](../semantics.md).

## Milestones

1. **Syntax and interchange.** Build a total S-expression reader and printer.
   Preserve UTF-16 metadata, literal codes, references, positions and flags.
   Check the version, tables, arities and field types against the Scala registry.
   Prove that reading a printed well-formed program gives that exact program.
   Comments and formatting may change. Check both directions against Scala,
   including malformed examples and snapshots with TASTy dependencies.
2. **Executable fragment.** Evaluate XLang directly, starting with variables,
   integers, booleans, let, conditionals, first-order recursion and contracts.
   Run a recursive Scala example from export through Lean evaluation.
3. **Agreement.** Relate values and environments to Stainless.Semantics. Prove
   agreement for the common fragment, including failed contracts and JVM
   arithmetic. Use the existing fuel monotonicity lemmas when call counts differ.
4. **Functional data.** Add closures, tuples, algebraic data, matching, immutable
   arrays, sets, bags and maps. Extend the agreement relation to these values.
5. **Effects.** Give mutable cells, arrays and objects explicit identities.
   Preserve evaluation order, aliasing, old values, loop invariants and early
   returns. Test the returned value and observable state.
6. **Objects and control.** Model inheritance, method lookup, local definitions,
   exceptions, handlers and finally. Specify the accepted subset precisely.
7. **Transformations.** State preservation per extraction phase with explicit
   preconditions. Start with a small transformation and progress to imperative
   elimination and method lifting. Compare results with Stainless's recursive
   and code generation evaluators on the same inputs.
8. **GenC.** Relate source observations to C executions under explicit assumptions
   on integer widths, memory, aliasing and the supported GenC fragment.

## Proof boundaries

A successful parse establishes structural validity. Scala typing, ghost checks,
termination and verification are separate obligations. Unsupported constructs,
missing external interpretations and resource exhaustion must be distinguishable
from a program getting stuck. For quantified specifications, external code and
choice, state the model assumptions explicitly. An executable fragment should
never guess an answer to a logical question.

Keep the source interpreter independent of the transformations under test.
Establish the correspondence between the executable and mathematical semantics
in Lean. Cross-language tests check compatibility with the Scala implementation,
which is outside the Lean kernel. Regenerate checked-in syntax descriptions on
the Scala side and check freshness when the registry changes.
