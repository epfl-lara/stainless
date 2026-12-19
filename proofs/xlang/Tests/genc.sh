#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
stainless=${STAINLESS:-../../stainless-dotty}
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake build xlang
"$stainless" --skip-verification --export-xlang="$dir/scala.xlang" \
  ../../frontends/benchmarks/genc/valid/ArrayAlgorithms.scala
.lake/build/bin/xlang "$dir/scala.xlang" "$dir/lean.xlang"
lake env lean --run Tests/Arrays.lean "$dir/lean.xlang" > "$dir/observations"
"$stainless" --import-xlang="$dir/lean.xlang" --genc --genc-output="$dir/arrays.c"
"${CC:-cc}" -std=c11 -Wall -Wextra -fsanitize=undefined -fno-sanitize-recover=all \
  -I"$dir" Tests/GenC.c -o "$dir/check"
"$dir/check" < "$dir/observations"
