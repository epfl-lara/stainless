/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package termination

import org.scalatest.funsuite.AnyFunSuite

import stainless.extraction.ExtractionSummary
import stainless.verification.{VerificationComponent, VerificationReport}

/** Measure inference reports the user functions whose measure it inferred, and the processor that
  * inferred each, and the report table counts them.
  */
class MeasureInferenceSummarySuite extends AnyFunSuite with InputUtils {

  val source =
    """|import stainless.lang._
       |import stainless.collection._
       |
       |object Test {
       |  // A measure on the list, by the recursion processor
       |  def length(l: List[BigInt]): BigInt = l match {
       |    case Cons(_, t) => 1 + length(t)
       |    case Nil() => BigInt(0)
       |  }
       |
       |  // Mutually recursive: two measures, by a relation processor (the recursion processor takes single functions)
       |  def even(l: List[BigInt]): Boolean = l match {
       |    case Cons(_, t) => odd(t)
       |    case Nil() => true
       |  }
       |  def odd(l: List[BigInt]): Boolean = l match {
       |    case Cons(_, t) => even(t)
       |    case Nil() => false
       |  }
       |
       |  // A measure on the integer, by a relation processor
       |  def countdown(n: BigInt): BigInt = if (n <= 0) BigInt(0) else countdown(n - 1)
       |
       |  // A measure of the user's own, which is not inferred
       |  def user(n: BigInt): BigInt = {
       |    decreases(if (n < 0) BigInt(0) else n)
       |    if (n <= 0) BigInt(0) else user(n - 1)
       |  }
       |
       |  // Not recursive, so without a measure
       |  def twice(n: BigInt): BigInt = n + n
       |}""".stripMargin

  private def extract(using ctx: inox.Context): ExtractionSummary = {
    val (_, xlangProgram) = load(Seq(source))
    val run = VerificationComponent.run(extraction.pipeline)
    run.extract(xlangProgram.symbols)._2
  }

  private def inferred(summary: ExtractionSummary): Map[String, Set[String]] =
    summary.leafs.collect {
      case l @ ExtractionSummary.Leaf(MeasureInference) => l.summary.asInstanceOf[MeasureInference.SummaryData]
    }.foldLeft(MeasureInference.SummaryData())(_ ++ _).inferred.view.mapValues(_.map(_.name)).toMap

  test("The summary lists the user functions whose measure was inferred, by processor") {
    given inox.Context = stainless.TestContext.empty
    val actual = inferred(extract)
    assert(actual == Map(
      "recursion" -> Set("length"),
      "relation (sum)" -> Set("even", "odd", "countdown"),
    ), actual)
  }

  test("The summary is empty when measure inference is off") {
    given inox.Context = stainless.TestContext(inox.Options(Seq(optInferMeasures(false))))
    assert(inferred(extract).isEmpty)
  }

  test("The report table counts the inferred measures by processor") {
    val reporter = new CapturingReporter
    val base = stainless.TestContext.empty
    given ctx: inox.Context = inox.Context(reporter, base.interruptManager, base.options + inox.optNoColors(true), base.timers)
    new VerificationReport(Seq.empty, Set.empty, extract).emit(ctx)
    assert(reporter.infos.exists(_.contains("measures inferred: 4 (recursion: 1, relation (sum): 3)")), reporter.infos.mkString("\n"))
  }

  private class CapturingReporter extends inox.DefaultReporter(Set()) {
    var infos: List[String] = Nil
    override def clearProgress(): Unit = ()
    override def doEmit(msg: Message): Unit = msg match {
      case Message(INFO, _, msg) => infos :+= msg.toString
      case _ =>
    }
  }
}
