#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build
lake env lean -DwarningAsError=true Tests/ScalaSources.lean
lake env lean -DwarningAsError=true --run Tests/TailRec.lean
lake env lean -DwarningAsError=true --run Tests/Control.lean
lake env lean -DwarningAsError=true --run Tests/Syntax.lean Tests/*.genc
lake env lean -DwarningAsError=true --run Tests/Execution.lean Tests/*.genc
lake env lean -DwarningAsError=true Tests/Arrays.lean
test "$(.lake/build/bin/genc Tests/Scala2IR.genc --run viaCall 5)" = 15
test "$(.lake/build/bin/genc Tests/IR2C.genc --run arraySum 5)" = 11
