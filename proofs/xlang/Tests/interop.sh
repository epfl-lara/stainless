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
for codegen in false true; do
  "$stainless" --import-xlang="$dir/lean.xlang" --eval --functions=testSum --codegen="$codegen" > "$dir/result"
  grep -F 'BigInt("15")' "$dir/result"
done
