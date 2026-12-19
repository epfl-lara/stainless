#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
cp=${XLANG_CLASSPATH:-$(sbt -batch -error 'export stainless-core/Compile/fullClasspath' | tail -n 1)}
cd proofs/xlang
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
java -cp "$cp" Tools/Schema.java > "$tmp"
if [ "${1-}" = --check ]; then
  diff -u XLang/Syntax/Schema.lean "$tmp"
else
  cat "$tmp" > XLang/Syntax/Schema.lean
fi
