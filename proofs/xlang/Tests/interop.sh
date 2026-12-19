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

"$stainless" --skip-verification --export-xlang="$dir/objects.xlang" \
  Tests/Objects.scala ../../frontends/benchmarks/verification/valid/Exceptions1.scala
check_run() {
  expected=$1
  shift
  actual=$(.lake/build/bin/xlang "$dir/objects.xlang" --run "$@")
  if [ "$actual" != "$expected" ]; then
    echo "$* returned $actual, expected $expected" >&2
    exit 1
  fi
}
check_run 9 dispatched
check_run 5 stateful
check_run 11 local 8
check_run 14 localClass 10
check_run 0 safe -1
check_run 2 safe 2
check_run 100 safe 101
check_run 2 finallyRuns -10
check_run 7 earlyReturn 42
check_run -2 earlyReturn 105
check_run -1 withVars 102
