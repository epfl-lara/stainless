#!/bin/sh
# Pure Lean checks. No Scala installation is needed.
set -eu
cd "$(dirname "$0")/.."
lake build
for suite in Syntax Core Runtime Transform; do
  lake env lean -DwarningAsError=true "Tests/$suite.lean"
done
test "$(.lake/build/bin/xlang Tests/Sum.xlang --eval sum 5)" = 15
test "$(.lake/build/bin/xlang Tests/Sum.xlang --run sum 5)" = 15
expect_failure() {
  code=$1
  shift
  status=0
  .lake/build/bin/xlang Tests/Sum.xlang "$@" 2>/dev/null || status=$?
  test "$status" = "$code"
}
expect_failure 3 --eval sum -1
expect_failure 2 --run sum true
expect_failure 2 --eval sum
expect_failure 2 --eval sum i32:3
