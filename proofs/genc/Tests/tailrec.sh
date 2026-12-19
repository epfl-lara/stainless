#!/bin/sh
# Run after lake build and sbt stainless-dotty/stage.
set -eu
cd "$(dirname "$0")/.."
stainless=${STAINLESS:-../../frontends/dotty/target/universal/stage/bin/stainless-dotty}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

check_pair() {
  fixture=$(basename "$1" .scala)
  snapshots="$dir/$fixture"
  "$stainless" --skip-verification --genc --genc-output="$dir/$fixture.c" \
    --genc-export-trees="$snapshots" "$1"
  result=$(.lake/build/bin/genc "$snapshots/StructInlining.genc" --check-tail-all \
    "$snapshots/TailRecElim.genc")
  printf '%s\n' "$result"
  # Detect a pass that silently stops eliminating recursion.
  case "$fixture" in
    TailEffects) expected=3 ;;
    TailRecFreshNames) expected=4 ;;
    *) expected=1 ;;
  esac
  actual=$(printf '%s\n' "$result" | grep -Ec '\((guarded|loop|labelled)\)$' || :)
  if [ "$actual" -ne "$expected" ]; then
    echo "$fixture expected $expected loop rewrites, checked $actual" >&2
    exit 1
  fi
}

check_pair Tests/Example.scala
check_pair Tests/TailEffects.scala
for stage in StructInlining TailRecElim; do
  diff -u "Tests/$stage.genc" "$dir/Example/$stage.genc"
  diff -u "Tests/effects/$stage.genc" "$dir/TailEffects/$stage.genc"
done
"${CC:-cc}" -std=c11 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
  -I"$dir" Tests/TailEffects.c "$dir/TailEffects.c" -o "$dir/effects"
"$dir/effects"

check_pair Tests/TailCalls.scala
.lake/build/bin/genc "$dir/TailCalls/StructInlining.genc" --check-tail \
  "$dir/TailCalls/TailRecElim.genc" rotate
for stage in StructInlining TailRecElim; do
  file="$dir/TailCalls/$stage.genc"
  test "$(.lake/build/bin/genc "$file" --run rotate 2 10 20 30)" = 20
  test "$(.lake/build/bin/genc "$file" --run rotate 4 10 20 30)" = 30
  test "$(.lake/build/bin/genc "$file" --run rotate 6 10 20 30)" = 10
  test "$(.lake/build/bin/genc "$file" --run rotate 3 10 20 30)" = 30
done

benchmarks=../../frontends/benchmarks/genc/valid
for input in "$benchmarks"/TailRec*.scala "$benchmarks"/Global.scala "$benchmarks"/GlobalUninitialized.scala "$benchmarks"/ImageProcessing.scala; do
  check_pair "$input"
done
