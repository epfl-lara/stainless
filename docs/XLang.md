# XLang program snapshots

```sh
stainless --export-xlang=program.xlang A.scala B.scala
stainless --import-xlang=program.xlang
```

Export records the arguments of the [frontend callback](../core/src/main/scala/stainless/frontend/CallBack.scala)
after Scala extraction, including units loaded from TASTy. It writes the file before
preprocessing, filtering and lowering, even if a later verification condition fails.
Use `--skip-verification` on export to skip VC generation and checking.

Import supplies the same units to the ordinary callback in the same order. Pass
verification options such as `--batched`, `--functions` and `--solvers` on the new
invocation. GenC can also start from the file with `--import-xlang=program.xlang --genc`.
Source locations remain available for diagnostics. The standalone CLI does not read
the original source files to display excerpts.

Use trusted snapshots. Import bypasses Scala type checking and the frontend's
fragment and ghost checks. A verification result concerns the imported trees,
including which definitions they mark as library, external, or exempt from checks.
It cannot establish that the trees correspond to a particular Scala source file.

## Version 1

A file is one UTF-8 S-expression. The syntax borrows from SMT-LIB 3 and has its
own grammar for XLang. It preserves explicit types, flags, contracts, argument order
and tree nesting. For example, here is a complete program with a postcondition,
omitting optional positions.

```lisp
(stainless-program 1 xlang
  (files)
  (symbols (s!0 ("Example")) (s!1 ("Example" "inc")))
  (identifiers
    (i!0 "Example" 0)
    (i!1 "Example" 1 s!0)
    (i!2 "inc" 0 s!1)
    (i!3 "x" 0)
    (i!4 "res" 0))
  (unit "Example.scala"
    (unit-def i!0 () () ((module i!1 () () (i!2) () ())) true)
    ()
    ((define-fun i!2 () ((val i!3 (Int) ())) (Int)
       (ensuring
         (+ (var i!3 (Int) ()) (int 1))
         (lambda ((val i!4 (Int) ()))
           (> (var i!4 (Int) ()) (var i!3 (Int) ()))))
       ((final))))
    ()))
```

The first three lists are tables shared by all units.

* `files` associates file references with quoted source paths for positions.
* `symbols` associates symbol references with lists of path components.
* `identifiers` entries have a reference, a quoted name, a numeric name suffix
  and an optional symbol reference. Use the reference for identity. Two
  identifiers may have the same name, and distinct overriding methods may share
  one symbol. The reader allocates fresh JVM identities on each import.

Each following `unit` contains a quoted path, a `UnitDef`, then separate lists of
class, function and type definitions. The unit and its modules refer to these
definitions by identifier. A function contains its identifier, type parameters,
parameters, return type, full body and flags. The full body includes specifications.

[The constructor table](../core/src/main/scala/stainless/extraction/xlang/XLangNodes.scala)
assigns a tag to each node. The fields of a case class follow its Scala constructor
order. The table gives the field order explicitly for other definitions. For example,
`(while cond body pred pred2 flags)` has two optional predicates. The `jvm-div` and
`jvm-rem` tags stand for XLang `Division` and `Remainder` with the semantics of their
operand types. The printer performs no SMT lowering.

* A node is `(tag field ...)`, including parentheses for nullary constructors.
  A non-singleton tree may end with `:pos (file line column offset)` or
  `:pos (file line column offset endLine endColumn endOffset)`.
* A sequence is `(item ...)`, a pair is `(a b)`, and an option is `()` or `(value)`.
  The entries of a large array are pairs ordered by index.
* Integers are signed decimal atoms, booleans are `true` or `false`, and character
  codes are decimal. A string literal holds a list of integer character codes,
  preserving the distinction between a supplementary code point and a surrogate pair.
* Bit-vector and floating-point bit patterns are binary atoms such as `#b101`,
  most significant bit first. The other fields specify the full width. Pad on the
  left with zeros as needed, even for signed values.
* Inside quoted metadata strings, double a quote and use `\u{hex}` for a UTF-16
  code unit such as a backslash (`\u{5c}`). Outside strings, `;` starts a line comment.

The Scala API is [`XLangIO.write` and `XLangIO.read`](../core/src/main/scala/stainless/extraction/xlang/XLangIO.scala).
When extending the syntax, register the constructor in both directions via the
table. Changes to the meaning, arity or field order of existing tags require a new
format version.
