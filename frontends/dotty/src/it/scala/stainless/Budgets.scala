/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import java.io.File
import java.nio.charset.StandardCharsets
import java.nio.file.Files

import _root_.io.circe.*
import _root_.io.circe.generic.semiauto.*
import _root_.io.circe.parser.*
import _root_.io.circe.syntax.*

import inox.solvers.smtlib.{optCVC4Rlimit, optCVC5Rlimit, optZ3Rlimit}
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
 *    "overrides": {
 *      "verification/valid/Foo": { "smt-z3": { "rlimit": 60 } },
 *      "verification/valid/Bar": { "princess": { "tags": ["slow-without-vc-cache"] } }
 *    }
 *  }
 *  }}}
 *  `rlimit` is the resource limit of each check, in millions of units (`--z3-rlimit`,
 *  `--cvc4-rlimit`, `--cvc5-rlimit`), `unrollBound` the unroll bound of each verification condition
 *  (`--unroll-bound`), and `terminationWork` scales the limits of the queries of the termination
 *  checker (`--termination-work`). `partialEvalWork` scales those of the partial evaluator
 *  (`--partial-eval-work`); no suite sets it, as the default work of 1.0 gives the queries of the
 *  benchmarks that partially evaluate calls about 100 times what they need. The timeout of the suite
 *  stays as a backstop.
 *
 *  `tags` tag a benchmark with a solver, for the builds to leave it out by tag (see
 *  [[ComponentTestSuite.skippedTags]]):
 *  - `slow`: slow in any case, such as the equivalence-checking benchmarks that try many strategies.
 *    Stainless CI and Inox's downstream builds leave them out, and Stainless Nightly runs them.
 *  - `slow-without-vc-cache`: slow only when the VC cache doesn't hold its VCs, such as the
 *    Princess benchmarks whose VCs z3 proves too. Inox's downstream builds, which can't use the VC
 *    cache, leave them out.
 *  An override that only tags a benchmark doesn't count towards the [[maxOverrides]] of the suite.
 *
 *  The budgets are proposed by a calibration run (see [[Calibration]] and
 *  `scripts/propose-budgets.py`).
 */
object Budgets:

  /** The benchmarks that a budget may override, over all its solvers, so that most benchmarks share the
   *  limits of their suite.
   */
  val maxOverrides: Int = 5

  case class Limits(rlimit: Option[Int] = None, unrollBound: Option[Int] = None, terminationWork: Option[Double] = None,
                    partialEvalWork: Option[Double] = None, tags: Option[Seq[String]] = None):
    /** These limits, with those of `other` where these have none. */
    def orElse(other: Limits): Limits =
      Limits(rlimit.orElse(other.rlimit), unrollBound.orElse(other.unrollBound), terminationWork.orElse(other.terminationWork),
        partialEvalWork.orElse(other.partialEvalWork), tags.orElse(other.tags))

    /** Whether these limits only tag a benchmark. */
    def onlyTags: Boolean = copy(tags = None) == Limits()

  case class Budget(budgets: Map[String, Limits], overrides: Map[String, Map[String, Limits]] = Map.empty):
    /** The tags of the benchmark `name` with `solver`, or with any solver when there is none. */
    def tags(name: String, solver: Option[String]): Set[String] =
      overrides.get(name).toSeq.flatMap(bySolver => solver.fold(bySolver.values.toSeq)(bySolver.get(_).toSeq))
        .flatMap(_.tags.getOrElse(Seq.empty)).toSet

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
      val overridden = budget.overrides.count(_._2.values.exists(!_.onlyTags))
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
      if solver == "smt-cvc4" then Seq(optCVC4Rlimit(r))
      else if solver == "smt-cvc5" then Seq(optCVC5Rlimit(r))
      else if solver.contains("z3") then Seq(optZ3Rlimit(r))
      else Seq()
    }
    rlimit ++
      limits.unrollBound.map(optUnrollBound(_)) ++
      limits.terminationWork.map(termination.optTerminationWork(_)) ++
      limits.partialEvalWork.map(verification.optPartialEvalWork(_))

/** The calibration run of the suites, which records what each benchmark needs instead of bounding it by
 *  the budget of its suite.
 *
 *  It is enabled by the system property `calibrate`, the directory where each benchmark writes what it
 *  needed (see [[Calibration.Usage]]). The benchmarks then run with the limits of
 *  [[Calibration.generous]], and their timeout as a backstop.
 *
 *  The termination checker searches for measures: most of its queries are expected to fail, and how
 *  much work they may do decides which measure is found, not only whether one is. What a benchmark
 *  needs of it is therefore found by its outcome rather than by its queries: a benchmark that runs the
 *  termination checker is run with each termination work of [[Calibration.terminationLadder]] in
 *  turn, until its test passes. The system property `calibrate-id-shift`
 *  creates that many identifiers before each benchmark, so that a second run with another numbering
 *  of the identifiers shows how much what they need depends on it.
 *
 *  The system property `resource-usage` records the same in a run that keeps the budgets of the suites,
 *  in the directory that it names. Unlike durations, the resources and unrollings of a benchmark don't
 *  depend on the machine and its load, so CI compares those of two builds to find the benchmarks that a
 *  change makes harder for the solvers.
 */
object Calibration:

  private def dir(property: String): Option[File] = sys.props.get(property).filter(_.nonEmpty).map(File(_))

  /** Whether this is a calibration run, whose benchmarks run with the limits of [[generous]]. */
  def enabled: Boolean = dir("calibrate").isDefined

  /** The directory where each benchmark writes what it needed: that of a calibration run, or of a run
   *  that records the resource usage of the benchmarks with the budgets of their suites.
   */
  val directory: Option[File] = dir("calibrate").orElse(dir("resource-usage"))

  val idShift: Int = sys.props.get("calibrate-id-shift").flatMap(_.toIntOption).getOrElse(0)

  /** The limits of the verification conditions in a calibration run, which are much higher than any
   *  budget: what a benchmark needs is only recorded for the conditions that are conclusive within them.
   */
  val generous: Budgets.Limits = Budgets.Limits(
    rlimit = Some(sys.props.get("calibrate-rlimit").flatMap(_.toIntOption).getOrElse(2000)),
    unrollBound = Some(sys.props.get("calibrate-unroll-bound").flatMap(_.toIntOption).getOrElse(-1))
  )

  /** The termination work that a benchmark that runs the termination checker is calibrated with, in
   *  turn, until its test passes. Each step doubles the work, so the steps before the one that passes
   *  take at most as long as it does.
   */
  val terminationLadder: Seq[Double] = Seq(0.25, 0.5, 1.0, 2.0, 4.0, 8.0)

  /** The limits that a benchmark of a suite that is calibrated by outcome (see
   *  [[Budgeted.calibratedByOutcome]]) is calibrated with, in turn, until its test passes. Each step
   *  scales all the limits by the margins of `scripts/propose-budgets.py` (×2 on the resource limit and
   *  the termination work, ×1.25 on the unroll bound), so that the margin of a budget over the step
   *  that passed is about one step.
   */
  val outcomeLadder: Seq[Budgets.Limits] = (0 to 6).map { k =>
    Budgets.Limits(
      rlimit = Some(1 << k),
      unrollBound = Some(math.ceil(4 * math.pow(1.25, k)).toInt),
      terminationWork = Some(math.min(8.0, 0.25 * (1 << k))))
  }

  /** Whether the benchmarks of a configuration with `options` run the termination checker. */
  def checksTermination(options: inox.Options): Boolean =
    options.findOptionOrDefault(termination.optCheckMeasures) != stainless.utils.YesNoOnly.No

  /** The options of a calibration run besides its limits: every verification condition is checked,
   *  rather than only those that are checked before the first one that fails (`--fail-early`,
   *  `--fail-invalid`). Which ones these are depends on the order in which the verification conditions
   *  are checked in parallel, and each of them may be the first to be checked in a later run.
   */
  val options: Seq[inox.OptionValue[?]] =
    Seq(verification.optFailEarly(false), verification.optFailInvalid(false))

  /** What a benchmark needed with a solver.
   *
   *  @param test             the name of the test, as the suite reports it (such as
   *                          `stainless.verification.VerificationSuite :: verification/valid/Foo
   *                          solver=smt-z3 lucky=false check=true`)
   *  @param configuration    the key of the configuration of the suite, see [[configurationKey]]
   *  @param conditions       the verification conditions of the benchmark
   *  @param inconclusive     those of them that were inconclusive, which aren't counted
   *  @param resources        the resources of the largest check of a verification condition, in units
   *                          of the solver's resource limit
   *  @param unrollings       the most unrollings of a verification condition
   *  @param terminationWork  the lowest termination work of [[terminationLadder]] with which the test
   *                          of the benchmark passed, if it runs the termination checker and passed
   *  @param seconds          how long the benchmark took, with that termination work
   *  @param totalResources   the resources of all the checks of all the verification conditions,
   *                          inconclusive ones included: the work of the solvers that count it
   *  @param totalUnrollings  the unrollings of all the verification conditions, inconclusive ones
   *                          included
   */
  case class Usage(suite: String, benchmark: String, solver: String, test: String, configuration: String,
                   idShift: Int, conditions: Int, inconclusive: Int,
                   resources: Option[Long], unrollings: Option[Int],
                   terminationWork: Option[Double], seconds: Double,
                   totalResources: Option[Long], totalUnrollings: Option[Int])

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

  /** Records what the benchmark `benchmark` of `suite`, whose test is `test`, needed in its `report`,
   *  in the `configuration` of the suite, with all its `options`: the termination work
   *  `terminationWork` with which its test passed, if it runs the termination checker, and its time in
   *  `seconds`. A benchmark that is calibrated by outcome needs the limits `passed` of the step of
   *  [[outcomeLadder]] that it passed with, rather than what its verification conditions used.
   */
  def record(suite: String, benchmark: String, test: String, configuration: inox.Options, options: inox.Options,
             report: AbstractReport[?], terminationWork: Option[Double], seconds: Double,
             passed: Option[Budgets.Limits] = None): Unit =
    for dir <- directory do
      val records = verificationRecords(report)
      val counted = records.filterNot(_.status.isInconclusive)
      val solver = Budgets.solverOf(options)
      val config = configurationKey(configuration)
      val allResources = records.flatMap(_.resources)
      val allUnrollings = records.flatMap(_.unrollings)
      val usage = Usage(suite, benchmark, solver, test, config, idShift,
        conditions = records.size, inconclusive = records.size - counted.size,
        resources = passed.fold(counted.flatMap(_.resourceUsage).maxOption)(_.rlimit.map(_ * 1000000L)),
        unrollings = passed.fold(counted.flatMap(_.unrollings).maxOption)(_.unrollBound),
        terminationWork = passed.fold(terminationWork)(_.terminationWork), seconds = seconds,
        totalResources = Option.when(allResources.nonEmpty)(allResources.sum),
        totalUnrollings = Option.when(allUnrollings.nonEmpty)(allUnrollings.sum))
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

  /** Whether the benchmark `name` is left out by its tags with `solver`, or with any solver when there
   *  is none: when the budget of the suite gives it a tag that the build leaves out (see
   *  [[ComponentTestSuite.skippedTags]]).
   */
  protected def skippedByTags(name: String, solver: Option[String] = None): Boolean =
    ComponentTestSuite.skippedTags.nonEmpty && budget.exists(_.tags(name, solver).exists(ComponentTestSuite.skippedTags))

  /** The options of a calibration run besides its limits (see [[Calibration.options]]). */
  protected def calibrationOptions: Seq[inox.OptionValue[?]] = Calibration.options

  /** The options that bound the queries of the benchmark `name` with the solver of `options`: its
   *  budget, or the generous limits and other options of a calibration run (see [[Calibration]]).
   */
  protected def budgetOptions(name: String, options: inox.Options): Seq[inox.OptionValue[?]] =
    val solver = Budgets.solverOf(options)
    if Calibration.enabled then Budgets.options(Calibration.generous, solver) ++ calibrationOptions
    else budget.flatMap(_.limits(name, solver)).toSeq.flatMap(Budgets.options(_, solver))

  /** Whether a calibration run finds the limits of the verification conditions of a benchmark by its
   *  outcome, as it does for the termination work: by running it with each step of
   *  [[Calibration.outcomeLadder]] in turn, until its test passes. This suits the suites whose
   *  benchmarks search with their verification conditions, such as equivalence checking, which moves
   *  on to its next strategy when one is inconclusive: how much a condition may use then decides what
   *  is found and how long the conditions that fail take, not only whether one is proved.
   */
  protected def calibratedByOutcome: Boolean = false

  /** Runs and checks the benchmark `name` of the suite, in its `configuration`, and records what it
   *  needed in a calibration run (see [[Calibration]]), under the name of its `test`. `run` runs it
   *  with the given options added to those of its budget, and returns the options it ran with, its report, and what `check` checks.
   *  A calibration run of a benchmark that checks termination runs it with each termination work of
   *  [[Calibration.terminationLadder]] in turn, until `check` passes.
   */
  protected def budgeted[R](name: String, test: String, configuration: inox.Options)
                           (run: Seq[inox.OptionValue[?]] => (inox.Options, Option[AbstractReport[?]], R))
                           (check: R => Unit): Unit =
    var checksTermination = false
    def once(work: Option[Double]): Unit =
      val start = System.nanoTime
      val (options, report, result) = run(work.map(termination.optTerminationWork(_)).toSeq)
      checksTermination = Calibration.checksTermination(options)
      def record(w: Option[Double]): Unit = report.foreach(r =>
        Calibration.record(budgetName, name, s"${getClass.getName} :: $test", configuration, options, r, w,
          (System.nanoTime - start) / 1e9))
      // Recorded before the results are checked, so that a failing test doesn't keep the benchmark
      // from being calibrated, and again with the termination work once it passed
      record(None)
      check(result)
      if checksTermination then record(work)

    def climb(steps: List[Double]): Unit = steps match
      case work :: (rest @ (_ :: _)) =>
        scala.util.Try(once(Some(work))) match
          case scala.util.Failure(e) if checksTermination => climb(rest)
          case scala.util.Failure(e) => throw e
          case scala.util.Success(_) => ()
      case work :: Nil => once(Some(work))
      case Nil => once(None)

    def onStep(limits: Budgets.Limits): Unit =
      val start = System.nanoTime
      val (options, report, result) = run(Budgets.options(limits, Budgets.solverOf(configuration)))
      check(result)
      report.foreach(r => Calibration.record(budgetName, name, s"${getClass.getName} :: $test", configuration, options, r,
        limits.terminationWork, (System.nanoTime - start) / 1e9, passed = Some(limits)))

    def climbByOutcome(steps: List[Budgets.Limits]): Unit = steps match
      case limits :: (rest @ (_ :: _)) =>
        if scala.util.Try(onStep(limits)).isFailure then climbByOutcome(rest)
      case limits :: Nil => onStep(limits)
      case Nil => once(None)

    if !Calibration.enabled then once(None)
    else if calibratedByOutcome then climbByOutcome(Calibration.outcomeLadder.toList)
    else climb(Calibration.terminationLadder.toList)
