/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import inox.utils.ASCIIHelpers.{Cell, Row}
import stainless.utils.JsonConvertions.given
import io.circe.*
import io.circe.syntax.*
import io.circe.generic.semiauto.*
import stainless.extraction.ExtractionSummary

import scala.util.{Left, Right}

object VerificationReport {

  /**
   * Similar interface to [[VCStatus]], but with text only data and all
   * inconclusive status mapped to [[Inconclusive]].
   */
  sealed abstract class Status(val name: String) {
    def isValid = this == Status.Valid || isValidFromCache || isTrivial
    def isValidFromCache = this == Status.ValidFromCache
    def isTrivial = this == Status.Trivial
    def isInvalid = this.isInstanceOf[Status.Invalid]
    def isInconclusive = this.isInstanceOf[Status.Inconclusive]
  }

  object Status {
    case object Valid extends Status("valid")
    case object ValidFromCache extends Status("valid from cache")
    case object Trivial extends Status("trivial")
    case class Inconclusive(reason: String) extends Status(reason)
    case class Invalid(reason: String) extends Status("invalid")

    def apply[Model <: StainlessProgram#Model](program: inox.Program)
                                              (status: VCStatus[program.Model])
                                              (using program.trees.PrinterOptions): Status = status match {
      case VCStatus.Invalid(VCStatus.CounterExample(model)) => Invalid("counter-example: " + model.asString)
      case VCStatus.Invalid(VCStatus.Unsatisfiable) => Invalid("unsatisfiable")
      case VCStatus.Valid => Valid
      case VCStatus.ValidFromCache => ValidFromCache
      case VCStatus.Trivial => Trivial
      case inconclusive => Inconclusive(inconclusive.name)
    }
  }

  given statusDecoder: Decoder[Status] = deriveDecoder
  given statusEncoder: Encoder[Status] = deriveEncoder

  case class Record(
    id: Identifier, pos: inox.utils.Position, time: Long,
    status: Status, solverName: Option[String], kind: String,
    derivedFrom: Identifier, smtId: Option[Int],
    // What each check of the solver spent, in the units of its resource limit (z3 and cvc5 only)
    resources: Seq[Long] = Seq.empty,
    // What the solver spent, as its resource limit counts it (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`, in
    // units rather than millions): the largest check
    resourceUsage: Option[Long] = None,
    // The unrollings that the solver performed, as `--unroll-bound` counts them (unrolling solvers only)
    unrollings: Option[Int] = None
  ) extends AbstractReportHelper.Record

  // The reports written before the resources were recorded have no `resources`
  given recordDecoder: Decoder[Record] = deriveDecoder[Record].prepare { cursor =>
    cursor.withFocus(_.mapObject(obj => if (obj.contains("resources")) obj else obj.add("resources", Json.arr())))
  }
  given recordEncoder: Encoder[Record] = deriveEncoder

  def parse(json: Json) = json.as[(Seq[Record], Set[Identifier])] match {
    case Right((records, sources)) => new VerificationReport(records, sources, ExtractionSummary.NoSummary)
    case Left(error) => throw error
  }

}

class VerificationReport(val results: Seq[VerificationReport.Record], val sources: Set[Identifier],
                          override val extractionSummary: ExtractionSummary, val skipped: Boolean = false)
  extends BuildableAbstractReport[VerificationReport.Record, VerificationReport] {
  import VerificationReport.{given, _}

  override val encoder = recordEncoder

  override def build(results: Seq[Record], sources: Set[Identifier]) =
    new VerificationReport(results, sources, ExtractionSummary.NoSummary, skipped)

  lazy val totalConditions: Int = results.size
  lazy val totalTime = results.map(_.time).sum
  lazy val totalValid = results.count(_.status.isValid)
  lazy val totalValidFromCache = results.count(_.status.isValidFromCache)
  lazy val totalTrivial = results.count(_.status.isTrivial)
  lazy val totalInvalid = results.count(_.status.isInvalid)
  lazy val totalUnknown = results.count(_.status.isInconclusive)

  override val name = VerificationComponent.name

  override def extraHeaders = Seq("kind", "status", "solver")

  override lazy val annotatedRows =
    if (skipped) Seq(RecordRow(FreshIdentifier("(ALL VCs Skipped)"), inox.utils.NoPosition, Level.Normal, Seq(), 0, None))
    else results map {
      case Record(id, pos, time, status, solverName, kind, _, smtId, _, resourceUsage, _) =>
        val level = levelOf(status)
        val solver = solverName getOrElse ""
        val extra = Seq(kind, status.name, solver)

        RecordRow(id, pos, level, extra, time, smtId, resourceUsage)
    }


  private def levelOf(status: Status) = {
    if (status.isValid) Level.Normal
    else if (status.isInconclusive) Level.Warning
    else Level.Error
  }

  override lazy val stats =
    ReportStats(totalConditions, totalTime, totalValid, totalValidFromCache, totalTrivial, totalInvalid, totalUnknown)

}