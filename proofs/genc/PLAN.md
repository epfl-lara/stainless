# GenC in Lean

1. Export snapshots of Scala2IR, Normalisation, Lifting, Referencing,
   StructInlining, TailRecElim and IR2C on demand. Keep identifiers for
   references to recursive definitions. Preserve declaration order.
2. Model both tree families with a checked syntax in Lean. Reuse the XLang
   tokenizer, metadata and parser proof. Prove that the reader undoes the
   writer on every checked tree.
3. Give an executable, fuel-bounded operational semantics to a common
   fragment. Track calls, control flow, local storage and updates. Use the
   existing checked signed arithmetic and distinguish undefined operations,
   unsupported syntax and fuel exhaustion.
4. Exercise every stage on real programs. Compare Lean observations with
   the generated C executable. Document the assumptions a future proof of
   each lowering will need, including aliasing and defined C arithmetic.
