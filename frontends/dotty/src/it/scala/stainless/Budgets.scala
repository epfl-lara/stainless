/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import java.io.File
import java.nio.charset.StandardCharsets
import java.nio.file.Files

import _root_.io.circe.*
import _root_.io.circe.generic.semiauto.*
import _root_.io.circe.parser.*
import _root_.io.circe.syntax.*

import inox.solvers.smtlib.{optCVC5Rlimit, optZ3Rlimit}
import inox.solvers.unrolling.optUnrollBound

/** The resource budgets of the test suites, which bound each query of their benchmarks by limits that
 *  don't depend on how loaded the machine is, so that a benchmark has the same results on every run.
 *
 *  The budget of a suite is in `frontends/benchmarks/budgets/<suite>.json`. It gives, for each solver
 *  that has a resource limit, the limits of every benchmark of the suite, and the overrides of at
 *  most [[maxOverrides]] benchmarks that need more:
 *  {{{
 *  {
 *    "budgets": { "smt-z3": { "rlimit": 10, "unrollBound": 24, "terminationWork": 1.0 } },
 *    "overrides": { "verification/valid/Foo": { "smt-z3": { "rlimit": 60 } } }
 *  }
 *  }}}
 *  `rlimit` is the resource limit of each check, in millions of units (`--z3-rlimit`,
 *  `--cvc5-rlimit`), `unrollBound` the unroll bound of each verification condition
 *  (`--unroll-bound`), and `terminationWork` scales the limits of the queries of the termination
 *  checker (`--termination-work`). The timeout of the suite stays as a backstop.
 *
 *  The budgets are proposed by a calibration run (see [[Calibration]] and
 *  `scripts/propose-budgets.py`).
 */
object Budgets:

  /** The benchmarks that a budget may override, over all its solvers, so that most benchmarks share the
   *  limits of their suite.
   */
  val maxOverrides: Int = 5

  case class Limits(rlimit: Option[Int] = None, unrollBound: Option[Int] = None, terminationWork: Option[Double] = None):
    /** These limits, with those of `other` where these have none. */
    def orElse(other: Limits): Limits =
      Limits(rlimit.orElse(other.rlimit), unrollBound.orElse(other.unrollBound), terminationWork.orElse(other.terminationWork))

  case class Budget(budgets: Map[String, Limits], overrides: Map[String, Map[String, Limits]] = Map.empty):
    /** The limits of the benchmark `name` (such as `verification/valid/Countable`) with `solver`. */
    def limits(name: String, solver: String): Option[Limits] =
      val overridden = overrides.get(name).flatMap(_.get(solver))
      (overridden, budgets.get(solver)) match
        case (Some(o), Some(b)) => Some(o.orElse(b))
        case (o, b) => o.orElse(b)

  given Decoder[Limits] = deriveDecoder
  given Encoder[Limits] = deriveEncoder[Limits].mapJson(_.dropNullValues)
  given Decoder[Budget] = deriveDecoder[Budget].prepare(_.withFocus(_.mapObject(obj =>
    if obj.contains("overrides") then obj else obj.add("overrides", Json.obj()))))
  given Encoder[Budget] = deriveEncoder

  def parse(json: String): Budget = decode[Budget](json).fold(throw _, identity)

  /** The budget of the suite `suite`, if it has one. */
  def load(suite: String): Option[Budget] =
    Option(getClass.getResource(s"/budgets/$suite.json")).map { url =>
      val budget = parse(String(url.openStream().readAllBytes(), StandardCharsets.UTF_8))
      val overridden = budget.overrides.size
      assert(overridden <= maxOverrides,
        s"The budget of $suite has $overridden overrides, more than the $maxOverrides that a suite may have")
      budget
    }

  /** The solver of `options`, which a budget names its limits by: the selected solvers, when there are
   *  several of them.
   */
  def solverOf(options: inox.Options): String =
    options.findOptionOrDefault(inox.optSelectedSolvers).toSeq.sorted.mkString(",")

  /** The options that bound each query of a benchmark by `limits`, with `solver`. */
  def options(limits: Limits, solver: String): Seq[inox.OptionValue[?]] =
    val rlimit = limits.rlimit.toSeq.flatMap { r =>
      if solver == "smt-cvc5" then Seq(optCVC5Rlimit(r))
      else if solver.contains("z3") then Seq(optZ3Rlimit(r))
      else Seq()
    }
    rlimit ++
      limits.unrollBound.map(optUnrollBound(_)) ++
      limits.terminationWork.map(termination.optTerminationWork(_))

/** The calibration run of the suites, which records what each benchmark needs instead of bounding it by
 *  the budget of its suite.
 *
 *  It is enabled by the system property `calibrate`, the directory where each benchmark writes what it
 *  needed (see [[Calibration.Usage]]). The benchmarks then run with the limits of
 *  [[Calibration.generous]], and their timeout as a backstop. The system property `calibrate-id-shift`
 *  creates that many identifiers before each benchmark, so that a second run with another numbering
 *  of the identifiers shows how much what they need depends on it.
 */
object Calibration:

  val directory: Option[File] = sys.props.get("calibrate").filter(_.nonEmpty).map(File(_))

  def enabled: Boolean = directory.isDefined

  val idShift: Int = sys.props.get("calibrate-id-shift").flatMap(_.toIntOption).getOrElse(0)

  /** The limits of a calibration run, which are much higher than any budget: what a benchmark needs is
   *  only recorded for the queries that answered within them.
   */
  val generous: Budgets.Limits = Budgets.Limits(
    rlimit = Some(sys.props.get("calibrate-rlimit").flatMap(_.toIntOption).getOrElse(2000)),
    unrollBound = Some(sys.props.get("calibrate-unroll-bound").flatMap(_.toIntOption).getOrElse(-1)),
    terminationWork = Some(sys.props.get("calibrate-termination-work").flatMap(_.toDoubleOption).getOrElse(8.0))
  )

  /** The options of a calibration run besides its limits: every verification condition is checked,
   *  rather than only those that are checked before the first one that fails (`--fail-early`,
   *  `--fail-invalid`). Which ones these are depends on the order in which the verification conditions
   *  are checked in parallel, and each of them may be the first to be checked in a later run.
   */
  val options: Seq[inox.OptionValue[?]] =
    Seq(verification.optFailEarly(false), verification.optFailInvalid(false))

  /** What a benchmark needed with a solver, over the queries that answered within their limits.
   *
   *  @param configuration          the key of the configuration of the suite, see [[configurationKey]]
   *  @param conditions             the verification conditions of the benchmark
   *  @param inconclusive           those of them that were inconclusive, which aren't counted
   *  @param resources              the resources of the largest check of a verification condition, in
   *                                units of the solver's resource limit
   *  @param unrollings             the most unrollings of a verification condition
   *  @param terminationResources   the resources of the largest check of the termination checker
   *  @param terminationUnrollings  the most unrollings of a query of the termination checker
   */
  case class Usage(suite: String, benchmark: String, solver: String, configuration: String, idShift: Int,
                   conditions: Int, inconclusive: Int,
                   resources: Option[Long], unrollings: Option[Int],
                   terminationResources: Option[Long], terminationUnrollings: Option[Int])

  given Encoder[Usage] = deriveEncoder

  /** A key of the configuration `options` of a suite, which tells its configurations apart, also those
   *  with the same solver (such as `smt-z3` with and without `--feeling-lucky`).
   */
  def configurationKey(options: inox.Options): String =
    "%08x".format(options.options.map(_.toString).sorted.mkString(" ").hashCode)

  /** The verification conditions of `report`, also of the reports of a run of the command line. */
  private def verificationRecords(report: AbstractReport[?]): Seq[verification.VerificationReport.Record] =
    report match
      case vr: verification.VerificationReport => vr.results
      case r: frontend.StainlessReports#Report => r.reports.flatMap(rr => verificationRecords(rr.report))
      case _ => Seq()

  /** Records what the benchmark `benchmark` of `suite` needed in its `report`, with the termination
   *  queries of its extraction `summary`, in the `configuration` of the suite, with all its `options`.
   */
  def record(suite: String, benchmark: String, configuration: inox.Options, options: inox.Options,
             report: AbstractReport[?], summary: extraction.ExtractionSummary): Unit =
    for dir <- directory do
      val records = verificationRecords(report)
      val counted = records.filterNot(_.status.isInconclusive)
      val queries = summary.leafs.collect {
        case l @ extraction.ExtractionSummary.Leaf(termination.MeasureInference) =>
          l.summary.asInstanceOf[termination.MeasureInference.SummaryData].queries
      }.foldLeft(inox.solvers.ResourceUsage.empty)(_ ++ _)
      val solver = Budgets.solverOf(options)
      val config = configurationKey(configuration)
      val usage = Usage(suite, benchmark, solver, config, idShift,
        conditions = records.size, inconclusive = records.size - counted.size,
        resources = counted.flatMap(_.resourceUsage).maxOption,
        unrollings = counted.flatMap(_.unrollings).maxOption,
        terminationResources = queries.usage,
        terminationUnrollings = queries.unrollings)
      val file = File(dir, s"$suite/${benchmark.replace('/', '~')}~$solver~$config.json")
      file.getParentFile.mkdirs()
      Files.writeString(file.toPath, usage.asJson.dropNullValues.spaces2 + "\n")

/** A test suite whose benchmarks are bounded by the budget of the suite (see [[Budgets]]), or by the
 *  generous limits of a calibration run (see [[Calibration]]).
 */
trait Budgeted:

  /** The name of the budget of the suite. */
  protected def budgetName: String = getClass.getSimpleName.stripSuffix("$")

  private lazy val budget: Option[Budgets.Budget] = Budgets.load(budgetName)

  /** The options of a calibration run besides its limits (see [[Calibration.options]]). */
  protected def calibrationOptions: Seq[inox.OptionValue[?]] = Calibration.options

  /** The options that bound the queries of the benchmark `name` with the solver of `options`: its
   *  budget, or the generous limits and other options of a calibration run (see [[Calibration]]).
   */
  protected def budgetOptions(name: String, options: inox.Options): Seq[inox.OptionValue[?]] =
    val solver = Budgets.solverOf(options)
    if Calibration.enabled then Budgets.options(Calibration.generous, solver) ++ calibrationOptions
    else budget.flatMap(_.limits(name, solver)).toSeq.flatMap(Budgets.options(_, solver))
