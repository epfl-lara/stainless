# Running the checks

Run these commands from `proofs/xlang`.

* `Tests/check.sh` builds with Lean alone. It checks the round trip, rejected
  documents, both evaluators, transformations and CLI exit statuses.
* `cd agreement && lake build` checks the proofs against the generated Stainless
  definitions. CI runs these checks and `Tools/schema.sh --check`.
* `Tests/interop.sh` needs a built Stainless launcher. It compares Scala and
  Lean on exported programs, including both Stainless evaluators, a recursive
  function, arrays, local definitions, classes and exception paths.
* `Tests/genc.sh` also needs a C compiler with the undefined behavior sanitizer.
  It compares array contents and return values in C with Lean observations.

Use `STAINLESS` to select the launcher and `CC` to select the compiler.
The two integration scripts create their inputs in temporary directories.
