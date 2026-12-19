#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
stainless=${STAINLESS:-../../stainless-dotty}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build xlang
"$stainless" --export-xlang="$dir/scala.xlang" Tests/Sum.scala
.lake/build/bin/xlang "$dir/scala.xlang" "$dir/lean.xlang"
.lake/build/bin/xlang "$dir/lean.xlang" "$dir/again.xlang"
cmp "$dir/lean.xlang" "$dir/again.xlang"
test "$(.lake/build/bin/xlang "$dir/lean.xlang" --eval testSum)" = 15
for codegen in false true; do
  "$stainless" --import-xlang="$dir/lean.xlang" --eval --functions=testSum --codegen="$codegen" > "$dir/result"
  grep -F 'BigInt("15")' "$dir/result"
done

"$stainless" --skip-verification --export-xlang="$dir/arrays.xlang" \
  ../../frontends/benchmarks/genc/valid/ArrayAlgorithms.scala Tests/ArrayCalls.scala
lake env lean --run Tests/Arrays.lean "$dir/arrays.xlang"
for f in sortedHead reversedHead; do
  answer=$(.lake/build/bin/xlang "$dir/arrays.xlang" --run "$f")
  for codegen in false true; do
    "$stainless" --import-xlang="$dir/arrays.xlang" --batched --eval --functions="$f" --codegen="$codegen" > "$dir/result"
    grep -A1 'Body evaluates to' "$dir/result" | grep -E "  $answer$"
  done
done
