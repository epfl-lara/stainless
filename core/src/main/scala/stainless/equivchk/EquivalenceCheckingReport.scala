package stainless
package equivchk

import stainless.extraction._
import stainless.extraction.xlang.{trees => xt}
import stainless.termination.MeasureInference
import stainless.utils.JsonWriter
import stainless.utils.JsonWriter.{constructor, toJson}
import stainless.utils.{CheckFilter, JsonUtils}
import stainless.verification.VerificationReport.{Status => VerificationStatus}
import stainless.verification._

object EquivalenceCheckingReport {

  enum Status {
    case Verification(status: VerificationStatus)
    case Equivalence(status: EquivalenceStatus)

    def isValid: Boolean = this match {
      case Verification(status) => status.isValid
      case Equivalence(EquivalenceStatus.Valid(_, _, _)) => true
      case _ => false
    }

    def isValidFromCache: Boolean = this match {
      case Verification(status) => status.isValidFromCache
      case Equivalence(EquivalenceStatus.Valid(_, fromCache, _)) => fromCache
      case _ => false
    }

    def isTrivial: Boolean = this match {
      case Verification(status) => status.isTrivial
      case Equivalence(EquivalenceStatus.Valid(_, _, trivial)) => trivial
      case _ => false
    }

    def isInvalid: Boolean = this match {
      case Verification(status) => status.isInvalid
      case Equivalence(EquivalenceStatus.Unequivalent | EquivalenceStatus.Unsafe | EquivalenceStatus.Wrong) => true
      case _ => false
    }

    def isInconclusive: Boolean = this match {
      case Verification(status) => status.isInconclusive
      case Equivalence(EquivalenceStatus.UnknownSafety | EquivalenceStatus.UnknownEquivalence) => true
      case _ => false
    }
  }

  enum EquivalenceStatus {
    case Valid(model: Identifier, fromCache: Boolean, trivial: Boolean)
    case Unequivalent
    case Unsafe
    case Wrong
    case UnknownSafety
    case UnknownEquivalence
  }

  case class Record(id: Identifier, pos: inox.utils.Position, time: Long,
                    status: Status, solverName: Option[String], kind: String,
                    derivedFrom: Identifier) extends AbstractReportHelper.Record

  given equivStatusWriter: JsonWriter[EquivalenceStatus] = {
    case EquivalenceStatus.Valid(model, fromCache, trivial) =>
      constructor("Valid", "model" -> model.toJson, "fromCache" -> fromCache.toJson, "trivial" -> trivial.toJson)
    case EquivalenceStatus.Unequivalent => constructor("Unequivalent")
    case EquivalenceStatus.Unsafe => constructor("Unsafe")
    case EquivalenceStatus.Wrong => constructor("Wrong")
    case EquivalenceStatus.UnknownSafety => constructor("UnknownSafety")
    case EquivalenceStatus.UnknownEquivalence => constructor("UnknownEquivalence")
  }

  given statusWriter: JsonWriter[Status] = {
    case Status.Verification(status) => constructor("Verification", "status" -> status.toJson)
    case Status.Equivalence(status) => constructor("Equivalence", "status" -> status.toJson)
  }

  given recordWriter: JsonWriter[Record] = record => ujson.Obj(
    "id" -> record.id.toJson,
    "pos" -> record.pos.toJson,
    "time" -> record.time.toJson,
    "status" -> record.status.toJson,
    "solverName" -> record.solverName.toJson,
    "kind" -> record.kind.toJson,
    "derivedFrom" -> record.derivedFrom.toJson
  )
}

class EquivalenceCheckingReport(override val results: Seq[EquivalenceCheckingReport.Record],
                                override val sources: Set[Identifier],
                                override val extractionSummary: ExtractionSummary) extends BuildableAbstractReport[EquivalenceCheckingReport.Record, EquivalenceCheckingReport] {
  import EquivalenceCheckingReport.{_, given}
  override protected val encoder: JsonWriter[Record] = recordWriter

  override protected def build(results: Seq[Record], sources: Set[Identifier]): EquivalenceCheckingReport =
    new EquivalenceCheckingReport(results, sources, ExtractionSummary.NoSummary)

  override val name: String = EquivalenceCheckingComponent.name

  override def extraHeaders = Seq("kind", "status", "solver")

  override lazy val annotatedRows: Seq[RecordRow] = results map {
    case Record(id, pos, time, status, solverName, kind, _) =>
      val statusName = status match {
        case Status.Verification(stat) => stat.name
        case Status.Equivalence(EquivalenceStatus.Valid(model, _, _)) => CheckFilter.fixedFullName(model)
        case Status.Equivalence(EquivalenceStatus.Wrong) => "signature mismatch"
        case Status.Equivalence(EquivalenceStatus.Unequivalent) => "not equivalent"
        case Status.Equivalence(EquivalenceStatus.Unsafe) => "unsafe"
        case Status.Equivalence(EquivalenceStatus.UnknownSafety) => "unknown safety"
        case Status.Equivalence(EquivalenceStatus.UnknownEquivalence) => "unknown equivalence"
      }
      val level = levelOf(status)
      val solver = solverName getOrElse ""
      val extra = Seq(kind, statusName, solver)
      RecordRow(id, pos, level, extra, time, None)
  }
  lazy val totalConditions: Int = results.size
  lazy val totalTime: Long = results.map(_.time).sum
  lazy val totalValid: Int = results.count(_.status.isValid)
  lazy val totalValidFromCache: Int = results.count(_.status.isValidFromCache)
  lazy val totalTrivial: Int = results.count(_.status.isTrivial)
  lazy val totalInvalid: Int = results.count(_.status.isInvalid)
  lazy val totalUnknown: Int = results.count(_.status.isInconclusive)

  private def levelOf(status: Status) = {
    if (status.isValid) Level.Normal
    else if (status.isInconclusive) Level.Warning
    else Level.Error
  }

  override lazy val stats: ReportStats =
    ReportStats(totalConditions, totalTime, totalValid, totalValidFromCache, totalTrivial, totalInvalid, totalUnknown)
}
