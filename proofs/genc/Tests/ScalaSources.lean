/- Copyright 2009-2026 EPFL, Lausanne -/
/- Review these sources together with both GenC.TailRec.validateCall_sound
   and GenC.TailRec.Control.checkChanges_sound.
   See proofs/genc/TAILREC.md. Tests/check.sh elaborates this file on every run,
   even if Lake reused the compiled proof. -/
def reviewed : List (String × String × UInt64) := [
  ("phases/TailRecElimPhase", include_str "../../../core/src/main/scala/stainless/genc/phases/TailRecElimPhase.scala", 9770045346609794565),
  ("ir/TailRecSimpTransformer", include_str "../../../core/src/main/scala/stainless/genc/ir/TailRecSimpTransformer.scala", 6327594607035319816),
  ("ir/TailRecTransformer", include_str "../../../core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala", 9122835137541739032),
  ("ir/FreshNames", include_str "../../../core/src/main/scala/stainless/genc/ir/FreshNames.scala", 8345242684511502723),
  ("ir/Transformer", include_str "../../../core/src/main/scala/stainless/genc/ir/Transformer.scala", 11713112450034246390),
  ("ir/IR", include_str "../../../core/src/main/scala/stainless/genc/ir/IR.scala", 3337707567670673775),
  ("ir/Visitor", include_str "../../../core/src/main/scala/stainless/genc/ir/Visitor.scala", 10685211636634653763),
  ]

#eval show IO Unit from do
  for (path, src, expected) in reviewed do
    unless hash src == expected do
      throw (IO.userError s!"{path}.scala changed (hash {hash src}). Review the tail recursion proof and tests in proofs/genc/TAILREC.md.")
