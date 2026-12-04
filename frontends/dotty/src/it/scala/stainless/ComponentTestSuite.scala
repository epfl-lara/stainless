/* Copyright 2009-2021 EPFL, Lausanne */

package stainless

import scala.concurrent.Await
import scala.concurrent.duration.*
import org.scalatest.time.Span
import org.scalatest.FixedThreadPoolParallelExecution
import stainless.utils.YesNoOnly
import extraction.ExtractionSummary
import extraction.xlang.{trees as xt}
import extraction.utils.DebugSymbols
import stainless.ComponentTestSuite.LoadedPrograms

import java.io.File

import inox.collections.{ConcurrentLookupMap, LookupSet}

// Note: this class extends FixedThreadPoolParallelExecution which extends ParallelTestExecution.
// When extending ParallelTestExecution, scalatest will create a new instance for each parallel test,
// running the class init code many times.
// Therefore, to avoid duplicating work, one should instead load the program (with loadPrograms)
// in the companion object and save it to a lazy val, and then call testAll with the program symbols
// (or other relevant functions). See for instance ImperativeSuite.
// Note that loadProgramsWithResource allows for arbitrary computation when desired.
// See for instance VerificationComponentTestSuite which loads check files.
//
// When a custom logic is necessary without involving testAll, care must be again taken to not
// run "heavy work" in the test class itself but rather in its companion object, saved in a lazy val.
// See for instance EvaluatorComponentTest.
trait ComponentTestSuite extends inox.TestSuite with inox.ResourceUtils with InputUtils with FixedThreadPoolParallelExecution with Budgeted { self =>

  override def threadPoolSize: Int =
    scala.sys.props.get("testcase-parallelism").flatMap(_.toIntOption).getOrElse(1)

  override protected def sortingTimeout: Span = Span.Max

  val component: Component

  override def configurations: Seq[Seq[inox.OptionValue[?]]] = Seq(
    Seq(
      inox.optSelectedSolvers(Set("smt-z3")),
      inox.optTimeout(300.seconds),
      verification.optStrictArithmetic(false),
      frontend.optBatchedProgram(true),
      termination.optInferMeasures(false),
      termination.optCheckMeasures(YesNoOnly.No),
    )
  )

  final override def createContext(options: inox.Options) = stainless.TestContext(options)

  override protected def optionsString(options: inox.Options): String = {
    "solver=" + options.findOptionOrDefault(inox.optSelectedSolvers).head + " " +
    "lucky=" + options.findOptionOrDefault(inox.solvers.unrolling.optFeelingLucky) + " " +
    "check=" + options.findOptionOrDefault(inox.solvers.optCheckModels)
  }

  protected def filter(ctx: inox.Context, name: String): FilterStatus = Test

  /** The options that the benchmark `name` (such as `verification/valid/Countable`) adds to each
    * configuration.
    */
  protected def options(name: String): Seq[inox.OptionValue[?]] =
    if (ComponentTestSuite.comparesFunctions(name.split('/').last))
      Seq(inox.solvers.unrolling.optFunctionEquality(inox.solvers.unrolling.FunctionEquality.Intensional))
    else Seq.empty

  def testAll(dir: String, lp: LoadedPrograms, identifierFilter: Identifier => Boolean = _ => true)
             (block: inox.Context ?=> (component.Analysis, inox.Reporter, xt.UnitDef, File) => Unit): Unit = {
    for {
      (unit, file) <- lp.unitsWithFile
      if unit.isMain
      name = unit.id.name
      // All the files are loaded, as benchmarks can use each other's definitions.
      if Sharded.keeps(s"$dir/$name")
    } {
      test(s"$dir/$name", ctx => filter(ctx, s"$dir/$name")) { testCtx ?=>
        budgeted(s"$dir/$name", s"$dir/$name ${optionsString(testCtx.options)}".stripTrailing, testCtx.options) { extra =>
          given ctx: inox.Context = testCtx.withOpts(budgetOptions(s"$dir/$name", testCtx.options) ++ options(s"$dir/$name") ++ extra*)
          for (_ <- 1 to Calibration.idShift) FreshIdentifier("shift")
          val defs = (unit.allFunctions(using lp.programSymbols).toSet ++ unit.allClasses).filter(identifierFilter)

          val deps = defs.flatMap(id => lp.programSymbols.dependencies(id) + id)
          val symbols = extraction.xlang.trees.NoSymbols
            .withClasses(lp.programSymbols.classes.values.filter(cd => deps(cd.id)).toSeq)
            .withFunctions(lp.programSymbols.functions.values.filter(fd => deps(fd.id)).toSeq)
            .withTypeDefs(lp.programSymbols.typeDefs.values.filter(td => deps(td.id)).toSeq)

          val run = component.run(extraction.pipeline)
          val (exSymbols, _) = run.extract(symbols)
          exSymbols.ensureWellFormed
          assert(ctx.reporter.errorCount == 0, "There were errors during pipeline extraction")

          val funs = inox.utils.fixpoint { (defs: Set[Identifier]) =>
            def derived(flags: Seq[run.trees.Flag]): Boolean =
              (defs & flags.collect { case run.trees.Derived(Some(id)) => id }.toSet).nonEmpty ||
                flags.contains(run.trees.Derived(None))

            defs ++
              exSymbols.functions.values.filter(fd => derived(fd.flags)).map(_.id) ++
              exSymbols.sorts.values.filter(sort => derived(sort.flags)).map(_.id)
          }(defs).toSeq.filter(exSymbols.functions.contains)

          val report: component.Analysis = Await.result(run.execute(funs, exSymbols, ExtractionSummary.NoSummary), Duration.Inf)
          (ctx.options, Some(report.toReport), (ctx, report))
        } { (ctx, report) =>
          given inox.Context = ctx
          block(report, ctx.reporter, unit, file)
        }
      }
    }
  }
}
object ComponentTestSuite extends inox.ResourceUtils with InputUtils {
  /** Which tags leave a benchmark out (see [[Budgets]]): `-Dskip-tags=a,b,-c` leaves out the
    * benchmarks with the tag `a` or `b`, unless they have the tag `c`. Stainless CI passes
    * `-Dskip-tags=slow,-princess`, and Inox's downstream builds, which can't use the VC cache,
    * `-Dskip-tags=slow`.
    */
  case class TagSelector(skipped: Set[String], kept: Set[String]) {
    def nonEmpty: Boolean = skipped.nonEmpty

    /** Whether a benchmark with `tags` is left out. */
    def skips(tags: Set[String]): Boolean = tags.exists(skipped) && !tags.exists(kept)
  }

  val skipTags: TagSelector = {
    val items = sys.props.get("skip-tags").toSeq.flatMap(_.split(',')).map(_.trim).filter(_.nonEmpty)
    val (kept, skipped) = items.partition(_.startsWith("-"))
    TagSelector(skipped.toSet, kept.map(_.drop(1)).toSet)
  }

  /** The benchmarks that compare functions, which they need intensional function equality for, as
    * Inox rejects such comparisons by default.
    */
  val comparesFunctions: Set[String] = Set("Countable", "Countable2", "Berardi1", "Berardi2", "Berardi3", "Berardi4")

  case class LoadedPrograms(unitsWithFile: Seq[(xt.UnitDef, File)], programSymbols: xt.Symbols)
  case class LoadedProgramsWithResource[R](lp: LoadedPrograms, resource: R)

  /** Keeps every file of a directory. The programs loaded with it are shared by the suites. */
  val keepAll: String => Boolean = _ => true

  // Several suites test the same directories (`imperative/valid` in ImperativeSuite and
  // TerminationSuite, `termination/valid` in TerminationSuite and TerminationVerificationSuite,
  // `verification/valid` in VerificationSuite and TerminationSuite), and compiling and extracting
  // the benchmarks is a large part of their time, so the directories loaded in full are loaded
  // once per JVM, recursively, and the suites share them. Symbols are immutable. A suite that
  // tests only the top level of a directory tests the units of the files directly in it, with
  // the symbols of the whole directory.
  private final class SharedLoad(dir: String) {
    lazy val lp: LoadedPrograms = load(dir, recursive = true, keepAll)
  }
  private val sharedLoads = ConcurrentLookupMap.empty[String, SharedLoad]

  /** The file that marks a subdirectory that the suites never load, such as benchmarks that are
    * to be run one by one. (Not a hidden file, which sbt leaves out of the resources.) */
  private val notLoadedMarker = "NOT_LOADED"

  /** Whether `file`, found under `dir`, is outside the subdirectories marked as not loaded. */
  private def isLoaded(dir: String, file: File): Boolean = {
    val root = File(getClass.getResource(s"/$dir").getPath).getCanonicalFile
    Iterator.iterate(file.getCanonicalFile.getParentFile)(_.getParentFile)
      .takeWhile(d => d != null && d != root)
      .forall(d => !File(d, notLoadedMarker).exists)
  }

  // Note: Scala files that are not kept will not even be loaded and extracted.
  def loadProgramsWithResource[R](dir: String, recursive: Boolean = false, keepOnly: String => Boolean = keepAll)
                                 (mkResource: LoadedPrograms => R): LoadedProgramsWithResource[R] = {
    val lp =
      if (keepOnly ne keepAll) load(dir, recursive, keepOnly)
      else {
        val all = sharedLoads.computeIfAbsent(dir)(_ => SharedLoad(dir)).lp
        if (recursive) all else topLevelOf(dir, all)
      }
    LoadedProgramsWithResource(lp, mkResource(lp))
  }

  /** Only the units of the files directly in `dir`. */
  private def topLevelOf(dir: String, lp: LoadedPrograms): LoadedPrograms = {
    val top = LookupSet.from(resourceFiles(dir, _.endsWith(".scala"), recursive = false).map(_.getCanonicalFile))
    lp.copy(unitsWithFile = lp.unitsWithFile.filter { case (_, file) => top(file.getCanonicalFile) })
  }

  private def load(dir: String, recursive: Boolean, keepOnly: String => Boolean): LoadedPrograms = {
    val fs = resourceFiles(dir, f => f.endsWith(".scala") && keepOnly(f), recursive).filter(isLoaded(dir, _)).toList
    val ctx: inox.Context = inox.TestContext.empty
    import ctx.given

    val (unitsWithFile, program) = loadFiles(fs.map(_.getPath))
    assert(ctx.reporter.errorCount == 0, "There should be no error while loading the files")

    val userFiltering = new DebugSymbols {
      val name = "UserFiltering"
      val context = ctx
      val s: xt.type = xt
      val t: xt.type = xt
    }

    val programSymbols = userFiltering.debugWithoutSummary(frontend.UserFiltering().transform)(program.symbols)._1
    programSymbols.ensureWellFormed
    LoadedPrograms(unitsWithFile, programSymbols)
  }

  def loadPrograms(dir: String, recursive: Boolean = false, keepOnly: String => Boolean = keepAll): LoadedPrograms =
    loadProgramsWithResource(dir, recursive, keepOnly)(_ => ()).lp
}
