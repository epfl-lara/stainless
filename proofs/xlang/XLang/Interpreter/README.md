# Executable fragments

The syntax checker accepts the complete snapshot vocabulary. Execution depends
on the reachable definitions and the operations the run encounters.

## First-order interpreter

`--eval` projects all functions reachable by calls from the entry point.
Parameters and return values are BigInt or Boolean. The projection recognizes
`int`, `bool`, `var`, `let`, `ite`, `neg`, `not`, `and`, `or`, `=>`, `+`, `-`,
`*`, `jvm-div`, `jvm-rem`, `<`, `>`, `<=`, `>=`, `assume`, `require`, `assert`,
`ensuring` with a unary lambda, annotations, decreases clauses and calls
without type arguments. Calls to external functions are rejected. The agreement
proof applies to the result of this projection.

## Extended interpreter

`--run` interprets raw expressions, starting in an empty heap. The Lean API also
accepts an array value as an argument, allocating an initial heap location.
The interpreter assumes well-typed trees in the supported subset.

* Variables use document-local identifiers. Lambdas capture the lexical
  environment. Local recursive functions retain their group and captured
  bindings. Fuel bounds nesting including calls and loop iterations.
* Data include integers, booleans, fixed-width integers, unit, character and
  string literals, tuples, constructors, sets, bags, maps with a default, and
  arrays. Integer arithmetic uses the core operators and wraps bit-vector
  results to their widths. Floating point, real arithmetic and the full set of
  casts and shift operations are outside this fragment.
* Matches support literals, wildcards, tuples, ADT and class constructors,
  class instance tests, alternatives and guards. Extractor and refinement
  patterns are outside the fragment.
* Heap locations identify mutable bindings, arrays and objects with mutable
  fields. Array updates, swaps, writes through aliases, functional updates,
  simple snapshots, loops, early returns and entry-state `old` are supported.
  A snapshot of a mutable array requires structurally comparable elements.
  Large arrays have a resource bound of one million elements.
* Dispatch follows shared symbol identifiers and a single parent chain.
  Constructor fields, local classes in scope and ordinary method calls are
  supported. The model assumes no custom equality, type-dependent dispatch,
  secondary constructors or inherited field initialization.
* Program exceptions can be caught, including ones raised by called functions.
  Throwing contracts and finalizers are checked. Failure of a contract is
  distinct from a thrown exception, missing operation and exhausted budget.
* The interpreter runs checks for executable specifications. It assumes prior
  ghost, frame, type and termination checks by Stainless. It supplies no
  quantifier solver, external interpretations, choice model or IO primitives.

The CLI returns 1 for malformed input, 2 for unsupported input or usage,
3 for a stuck run or an uncaught program exception, and 4 for exhausted fuel.
