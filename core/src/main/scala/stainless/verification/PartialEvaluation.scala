/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import inox.collections.*

import scala.concurrent.duration._

object DebugSectionPartialEval extends inox.DebugSection("partial-eval")

/** How much work the queries of the partial evaluator, which decide the conditions of its paths, may
  * each do when the solvers have a resource limit (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`), as a factor of a
  * number of millions of resource units per check for each solver and of
  * [[PartialEvalWork.baseUnrollBound]] unrollings, which replace the resource limits and the unroll
  * bound of the verification conditions for these queries, see [[transformers.SimplifierWithSolver]]. */
object optPartialEvalWork extends inox.DoubleOptionDef("partial-eval-work", 1.0, "<PosDouble>")

object PartialEvalWork {
  // The path conditions are small: on the benchmarks that partially evaluate calls, their queries
  // need at most 11 thousand resource units of z3 or cvc5 and 3 unrollings.
  val baseZ3Rlimit: Double = 1
  val baseCVC4Rlimit: Double = 1
  val baseCVC5Rlimit: Double = 1
  val baseUnrollBound: Int = 8

  private def scaled(base: Int, work: Double): Int = (base * work).round.toInt max 1
  // A limit of 0 would be no limit: the least work still gets a thousand resource units
  private def scaledRlimit(base: Double, work: Double): Double = base * work max 0.001

  /** The resource limits of each check of z3, cvc4 and cvc5, in millions of units, for the given work factor. */
  def z3Rlimit(work: Double): Double = scaledRlimit(baseZ3Rlimit, work)
  def cvc4Rlimit(work: Double): Double = scaledRlimit(baseCVC4Rlimit, work)
  def cvc5Rlimit(work: Double): Double = scaledRlimit(baseCVC5Rlimit, work)

  /** The unrolling bound of each query for the given work factor. */
  def unrollBound(work: Double): Int = scaled(baseUnrollBound, work)
}

class PartialEvaluation(override val s: extraction.Trees)
                       (override val t: s.type,
                        protected val semantics: inox.SemanticsProvider { val trees: s.type })
                       (using override val context: inox.Context)
  extends extraction.CachingPhase
     with extraction.NoSummaryPhase
     with extraction.IdentitySorts
     with extraction.SimpleFunctions { self =>

  import context.{given, _}
  import s._

  given givenDebugSection: DebugSectionPartialEval.type = DebugSectionPartialEval

  override protected final val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)]((fd, context) =>
    getDependencyKey(fd.id)(using context.symbols)
  )

  override protected def getContext(symbols: s.Symbols) = new TransformerContext(symbols)

  protected class TransformerContext(val symbols: s.Symbols) { self0 =>
    import symbols.{given, _}

    private class SimpleSimplifier(override val trees: self.s.type,
                                         override val symbols: self0.symbols.type,
                                         override val s: self.s.type,
                                         override val t: self.s.type)
                                        (using override val opts: inox.solvers.PurityOptions)
      extends transformers.PartialEvaluator with inox.transformers.SimplifierWithPath {
      override val pp = Env
    }
    private val simpleSimplifier =
      new SimpleSimplifier(s, self0.symbols, s, s)(using inox.solvers.PurityOptions.assumeChecked)

    private class SolvingSimplifier(override val trees: self.s.type,
                                          override val symbols: self0.symbols.type,
                                          override val s: self.s.type,
                                          override val t: self.s.type,
                                          override val context: inox.Context,
                                          override val semantics: self.semantics.type)
                                         (using override val opts: inox.solvers.PurityOptions)
      extends transformers.PartialEvaluator with transformers.SimplifierWithSolver {
      override val pp = Env
    }
    private val solvingSimplifier =
      new SolvingSimplifier(s, self0.symbols, s, s, self.context, self.semantics)(using inox.solvers.PurityOptions.assumeChecked)

    private val hasPartialEvalFlag: Set[Identifier] =
      symbols.functions.values.filter(_.flags contains s.PartialEval).map(_.id).toOrderedSet

    private val isSynthetic: Set[Identifier] =
      symbols.functions.values.filter(_.flags contains s.Synthetic).map(_.id).toOrderedSet

    private def invocationsToEval(id: Identifier): Set[Identifier] =
      symbols.callees(id) & hasPartialEvalFlag

    def shouldPartialEval(fd: FunDef): Boolean =
      invocationsToEval(fd.id).nonEmpty && !(fd.flags contains Synthetic)

    private def partialEval(fi: FunctionInvocation, path: Path, simple: Boolean = false): Expr = {
      if (simple)
        simpleSimplifier.transform(fi, simpleSimplifier.Env(path))
      else
        solvingSimplifier.transform(fi, solvingSimplifier.Env(path))
    }

    final def transform(fd: FunDef): FunDef = {
      val toEval = invocationsToEval(fd.id)

      def eval(e: Expr): Expr = symbols.transformWithPC(e)((e, path, op) => e match {
        case fi: FunctionInvocation if fi.id != fd.id && toEval(fi.id) =>
          reporter.debug(s" - Partially evaluating call to '${toEval.mkString(", ")}' in '${fd.id}' at ${fd.getPos}...")
          reporter.debug(s"   Path condition: $path")
          reporter.debug(s"   Before: $fi")

          val (elapsed, res) = timers.partialeval.runAndGetTime {
            partialEval(fi, path, simple = isSynthetic(fi.id))
          }

          reporter.debug(s"   After: ${res.get}")
          reporter.debug(s"   Time elapsed: " + "%.4f".format(elapsed.millis.toUnit(SECONDS)) + " seconds\n")
          res.get

        case _ => op.sup(e, path)
      })

      fd.copy(fullBody = eval(fd.fullBody), flags = fd.flags filterNot (_ == PartialEval))
    }
  }

  override protected def extractFunction(context: TransformerContext, fd: FunDef): (FunDef, Unit) = {
    (if (context `shouldPartialEval` fd) context.transform(fd) else fd, ())
  }
}

object PartialEvaluation {
  def apply(tr: extraction.Trees)(
    using ctx: inox.Context, sems: inox.SemanticsProvider { val trees: tr.type }
  ): extraction.ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } = {
    class Impl(override val s: tr.type, override val t: tr.type, override val semantics: sems.type)
      extends PartialEvaluation(s)(t, semantics)
    new Impl(tr, tr, sems)
  }
}
