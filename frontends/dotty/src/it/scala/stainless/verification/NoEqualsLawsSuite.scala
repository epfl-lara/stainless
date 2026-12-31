/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package verification

/** Programs that only verify with `--equals-laws=false`: their `equals` is not an equivalence relation, or the solver
  * does not prove that it is one.
  */
class NoEqualsLawsSuite extends VerificationComponentTestSuite {

  override def configurations = super.configurations.map {
    seq => Seq(extraction.methods.optEqualsLaws(false)) ++ seq
  }

  override protected def optionsString(options: inox.Options): String = ""

  import NoEqualsLawsSuite._

  testPosAll("noequalslaws/valid", valid)
}
object NoEqualsLawsSuite {
  private lazy val valid = ComponentTestSuite.loadPrograms("noequalslaws/valid")
}
