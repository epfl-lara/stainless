package stainless
package equivchk

import inox.utils.{NoPosition, Position}
import stainless.AbstractAnalysis
import stainless.extraction.ExtractionSummary
import stainless.verification.{VerificationAnalysis, VerificationReport}
import EquivalenceCheckingReport._

/** @param checked  the verification conditions that equivalence checking checked, over all its rounds */
class EquivalenceCheckingAnalysis(val sources: Set[Identifier],
                                  val records: Seq[Record],
                                  val extractionSummary: ExtractionSummary,
                                  val checked: Seq[VerificationReport.Record] = Seq.empty)
  extends AbstractAnalysis { self =>
  override val name: String = EquivalenceCheckingComponent.name
  override type Report = EquivalenceCheckingReport

  override def toReport: EquivalenceCheckingReport = new EquivalenceCheckingReport(records, sources, extractionSummary)
}
