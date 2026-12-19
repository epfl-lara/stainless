# Stainless XLang

[Plan and proof boundaries](PLAN.md) · [Format](../../docs/XLang.md)

Build from this directory with the pinned Lean toolchain. The library and
command line tool have no external package dependencies.

```sh
lake build
lake env lean Tests/Syntax.lean
lake exe xlang Tests/Sum.xlang
lake exe xlang Tests/Sum.xlang --eval sum 5
lake env lean Tests/Core.lean
lake exe xlang Tests/Sum.xlang /tmp/rewritten.xlang
```

`XLang.read` returns a `Program` carrying a proof that its tree passed the
schema validator. The tree retains all tables and positions. This representation
avoids generating a second set of 295 mutually recursive constructors.
`XLang.read_write` proves exact round-trip equality for every such program,
and `XLang.write_injective` proves injectivity. The writer normalizes whitespace
and discards comments. Quoted tokens retain their spelling and `metadata`
decodes their UTF-16 code units.

`Tools/schema.sh --check` compares the checked-in schema with the compiled
Scala registry using sbt and the JDK. Omit `--check` to regenerate.
`Tests/interop.sh` exports a fresh snapshot, rewrites it twice with Lean and
runs both Stainless evaluators. Set `STAINLESS` to an absolute launcher path
if the repository has no local `stainless-dotty` launcher. The checked-in
fixture has its absolute unit path replaced with a relative one.

The schema checks structure. Treat imports as trusted programs, as with the
Scala reader. In particular no theorem here certifies that a snapshot came
from the Scala frontend.
