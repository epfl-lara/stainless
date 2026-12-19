#!/bin/sh
set -eu
cd "$(dirname "$0")/../../.."
cp=${XLANG_CLASSPATH:-}
if [ -z "$cp" ]; then
  # GitHub Actions enables terminal formatting even when stdout is redirected.
  # Keep sbt's exit status and show its diagnostics if the export fails.
  if ! cp=$(sbt -batch -error -no-colors -supershell=false 'export stainless-core/Compile/fullClasspath'); then
    printf '%s\n' "$cp" >&2
    exit 1
  fi
fi
cd proofs/xlang
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
java -cp "$cp" Tools/Schema.java > "$tmp"
if [ "${1-}" = --check ]; then
  diff -u XLang/Syntax/Schema.lean "$tmp"
else
  cat "$tmp" > XLang/Syntax/Schema.lean
fi
