/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import org.scalatest._

class UncheckedSuite extends VerificationComponentTestSuite {
  private val solvers = Seq("smt-z3", "smt-cvc4", "smt-cvc5")

  override def configurations: Seq[Seq[inox.OptionValue[?]]] = {
    solvers.flatMap { solver =>
      super.configurations.map {
        seq => Seq(
          inox.optSelectedSolvers(Set(solver)),
          optFailEarly(true),
          inox.solvers.optCheckModels(false)) ++ seq
      }
    }
  }

  // The calibration keeps --fail-early: some of these verification conditions never end, and checking
  // all of them runs out of memory. What it doesn't measure is only needed by a verification condition
  // that the budget then stops, which these tests accept as unknown.
  override protected def calibrationOptions: Seq[inox.OptionValue[?]] = Seq.empty

  import UncheckedSuite._
  testUncheckedAll("verification/unchecked-invalid", uncheckedInvalid)
  testUncheckedAll("verification/unchecked-valid", uncheckedValid)
}
object UncheckedSuite {
  private lazy val uncheckedInvalid = ComponentTestSuite.loadPrograms("verification/unchecked-invalid")
  private lazy val uncheckedValid = ComponentTestSuite.loadPrograms("verification/unchecked-valid")
}
