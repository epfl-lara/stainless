#!/bin/sh
# Run after lake build and sbt stainless-dotty/stage.
set -eu
cd "$(dirname "$0")/.."
stainless=${STAINLESS:-../../frontends/dotty/target/universal/stage/bin/stainless-dotty}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

check_pair() {
  fixture=$1
  fn=$2
  snapshots="$dir/$fixture"
  "$stainless" --skip-verification --genc --genc-output="$dir/$fixture.c" \
    --genc-export-trees="$snapshots" "Tests/$fixture.scala"
  .lake/build/bin/genc "$snapshots/StructInlining.genc" --check-tail \
    "$snapshots/TailRecElim.genc" "$fn"
}

check_pair Example accumulate
for stage in StructInlining TailRecElim; do
  diff -u "Tests/$stage.genc" "$dir/Example/$stage.genc"
done
check_pair TailCalls rotate
for stage in StructInlining TailRecElim; do
  file="$dir/TailCalls/$stage.genc"
  test "$(.lake/build/bin/genc "$file" --run rotate 2 10 20 30)" = 20
  test "$(.lake/build/bin/genc "$file" --run rotate 4 10 20 30)" = 30
  test "$(.lake/build/bin/genc "$file" --run rotate 6 10 20 30)" = 10
  test "$(.lake/build/bin/genc "$file" --run rotate 3 10 20 30)" = 30
done
