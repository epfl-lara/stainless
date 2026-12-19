#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
stainless=${STAINLESS:-../../stainless-dotty}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

lake build
"$stainless" --skip-verification --genc --genc-output="$dir/example.c" \
  --genc-export-trees="$dir/example" Tests/Example.scala
"$stainless" --skip-verification --genc --genc-output="$dir/arrays.c" \
  --genc-export-trees="$dir/arrays" --export-xlang="$dir/arrays.xlang" \
  ../../frontends/benchmarks/genc/valid/ArrayAlgorithms.scala

# Compare the ordinary and instrumented C outputs with the same basename.
"$stainless" --skip-verification --genc --genc-output="$dir/plain/example.c" Tests/Example.scala
cmp "$dir/plain/example.c" "$dir/example.c"
cmp "$dir/plain/example.h" "$dir/example.h"
"$stainless" --skip-verification --genc --genc-output="$dir/robot.c" \
  --genc-export-trees="$dir/robot" ../../frontends/benchmarks/genc/valid/RobotCommands.scala

for stage in Scala2IR Normalisation Lifting Referencing StructInlining TailRecElim IR2C; do
  test -s "$dir/example/$stage.genc"
  test -s "$dir/arrays/$stage.genc"
  test -s "$dir/robot/$stage.genc"
done
lake env lean --run Tests/Syntax.lean "$dir"/example/*.genc "$dir"/arrays/*.genc "$dir"/robot/*.genc
lake env lean --run Tests/Execution.lean "$dir"/example/*.genc
(
  cd ../xlang
  lake build XLang >&2
  lake env lean --run Tests/Arrays.lean "$dir/arrays.xlang"
) > "$dir/observations"
lake env lean --run Tests/Arrays.lean "$dir/observations" "$dir"/arrays/*.genc
"${CC:-cc}" -std=c11 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
  -I"$dir" ../xlang/Tests/GenC.c -o "$dir/check"
"$dir/check" < "$dir/observations"
