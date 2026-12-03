/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package evaluators

import stainless.utils.JsonWriter
import stainless.utils.JsonWriter.{constructor, toJson}
import stainless.extraction.ExtractionSummary

object EvaluatorReport {

  sealed abstract class Status
  case class BodyFailed(error: String) extends Status
  case class PostFailed(bodyValue: String, error: String) extends Status
  case class PostInvalid(bodyValue: String) extends Status
  case class PostHeld(bodyValue: String) extends Status
  case class NoPost(bodyValue: String) extends Status

  given statusWriter: JsonWriter[Status] = {
    case BodyFailed(error) => constructor("BodyFailed", "error" -> error.toJson)
    case PostFailed(bodyValue, error) => constructor("PostFailed", "bodyValue" -> bodyValue.toJson, "error" -> error.toJson)
    case PostInvalid(bodyValue) => constructor("PostInvalid", "bodyValue" -> bodyValue.toJson)
    case PostHeld(bodyValue) => constructor("PostHeld", "bodyValue" -> bodyValue.toJson)
    case NoPost(bodyValue) => constructor("NoPost", "bodyValue" -> bodyValue.toJson)
  }

  /**
   * Hold the information relative to the evaluation of a function.
   *
   * [[id]]: function's identifier
   * [[pos]]: function's position
   * [[status]]: result of the evaluation, see above
   * [[time]]: amount of time that the evaluation took
   */
  case class Record(id: Identifier, pos: inox.utils.Position, status: Status, time: Long)
    extends AbstractReportHelper.Record {
    override val derivedFrom = id
  }

  given recordWriter: JsonWriter[Record] = record => ujson.Obj(
    "id" -> record.id.toJson,
    "pos" -> record.pos.toJson,
    "status" -> record.status.toJson,
    "time" -> record.time.toJson
  )
}

class EvaluatorReport(val results: Seq[EvaluatorReport.Record], val sources: Set[Identifier], override val extractionSummary: ExtractionSummary)
  extends BuildableAbstractReport[EvaluatorReport.Record, EvaluatorReport] {
  import EvaluatorReport.{given, _}

  override val encoder = recordWriter

  override def build(results: Seq[Record], sources: Set[Identifier]) =
    new EvaluatorReport(results, sources, ExtractionSummary.NoSummary)

  override val name = EvaluatorComponent.name

  override def extraHeaders = Seq("status")

  override lazy val annotatedRows = results map {
    case Record(id, pos, status, time) =>
      RecordRow(id, pos, levelOf(status), Seq(descriptionOf(status)), time, None)
  }

  private lazy val totalTime = (results map { _.time }).sum
  private lazy val totalValid = results count { r => levelOf(r.status) == Level.Normal }
  private lazy val totalInvalid = results.size - totalValid

  override lazy val stats =
    ReportStats(results.size, totalTime, totalValid, validFromCache = 0, trivial = 0, totalInvalid, unknown = 0)

  private def levelOf(status: Status) = status match {
    case PostHeld(_) | NoPost(_) => Level.Normal
    case _ => Level.Error
  }

  private def descriptionOf(status: Status): String = status match {
    case BodyFailed(error) => "crashed"
    case PostFailed(body, error) => "crashed in post"
    case PostInvalid(body) => "invalid post"
    case PostHeld(body) => "successful w/ valid post"
    case NoPost(body) => "successful"
  }
}

