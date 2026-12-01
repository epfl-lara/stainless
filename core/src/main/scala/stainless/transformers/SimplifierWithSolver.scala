/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package transformers

import scala.concurrent.duration._

import inox.solvers.optCheckModels

trait SimplifierWithSolver extends inox.transformers.SimplifierWithPC { self =>
  import trees._
  import symbols.{given, _}
  import inox.solvers.factoryToTimeoutableFactory

  val context: inox.Context
  import context.given

  protected val semantics: inox.SemanticsProvider {
    val trees: self.trees.type
  }

  protected val program: inox.Program {
    val trees: self.trees.type
    val symbols: self.symbols.type
  } = inox.Program(trees)(symbols)

  /** The solver that decides the conditions of the paths. With a resource limit for each solver
    * (`--z3-rlimit`, `--cvc4-rlimit`, `--cvc5-rlimit`), a query is bounded by the resource limits and the unrolling
    * bound of `--partial-eval-work` (see [[verification.PartialEvalWork]]), which don't depend on the load of the machine. They replace
    * those of the verification conditions, so that what the simplifier proves, and thus the
    * conditions that it produces, don't depend on them. The timeout (`--timeout`) then only bounds
    * the time outside of the solver. Otherwise, a query gets 150 ms. */
  protected lazy val solver = {
    val (timeout, limits) =
      if (inox.solvers.resourceLimited(context.options)) {
        (context.options.findOption(inox.optTimeout), SimplifierWithSolver.limits(context.options))
      } else {
        (Some(150.millis), Seq())
      }

    val factory = semantics.getSemantics(program)
      .getSolver(using context.withOpts(optCheckModels(false) +: limits*))
    val api = timeout match {
      case Some(to) => factory.withTimeout(to).toAPI
      case None => factory.toAPI
    }
    api.asInstanceOf[inox.solvers.SimpleSolverAPI {
      val program: self.program.type
    }]
  }

  class Env private (val path: Path) extends PathLike[Env] with SolvingPath {
    override def implies(cond: Expr): Boolean = {
      if (cond.getType != BooleanType()) return false
      solver.solveVALID(path `implies` cond).getOrElse(false)
    }

    override def merge(that: Env): Env = new Env(path `merge` that.path)
    override def negate: Env = new Env(path.negate)
    override def withBinding(p: (ValDef, Expr)): Env = new Env(path `withBinding` p)
    override def withBound(b: ValDef): Env = new Env(path `withBound` b)
    override def withCond(e: Expr): Env = new Env(path `withCond` e)

    override def toString: String = path.toString

    override def in(that: inox.transformers.SimplifierWithPC {
      val trees: self.trees.type
      val symbols: self.symbols.type
    }) = that match {
      // The `& that.type` trick allows to convince Scala that `sp` and `that` are actually equal...
      case sp: (inox.transformers.SimplifierWithPath & that.type) =>
        path.elements.foldLeft(sp.initEnv) {
          case (spEnvAcc, Path.CloseBound(vd, v)) => spEnvAcc.withBinding((vd, v))
          case (spEnvAcc, Path.OpenBound(vd)) => spEnvAcc.withBound(vd)
          case (spEnvAcc, Path.Condition(e)) => spEnvAcc.withCond(e)
        }
      case _ => super.in(that)
    }
  }

  object Env extends PathProvider[Env] {
    override val empty = new Env(Path.empty)
    override def apply(path: Path) = new Env(path)
  }

  override def initEnv = Env.empty
}

object SimplifierWithSolver {
  /** The options that bound each query of the simplifier when each solver has a resource limit, by
    * the work of `--partial-eval-work`: they replace the resource limits and the unroll bound of the
    * verification conditions. */
  def limits(options: inox.Options): Seq[inox.OptionValue[?]] = {
    import inox.solvers.smtlib.{optZ3Rlimit, optCVC4Rlimit, optCVC5Rlimit}
    import verification.{optPartialEvalWork, PartialEvalWork}
    val work = options.findOptionOrDefault(optPartialEvalWork)
    def replace(opt: inox.solvers.smtlib.RlimitOptionDef, rlimit: Double) =
      opt(if (options.findOptionOrDefault(opt) > 0) rlimit else 0)
    Seq(
      inox.solvers.unrolling.optUnrollBound(PartialEvalWork.unrollBound(work)),
      replace(optZ3Rlimit, PartialEvalWork.z3Rlimit(work)),
      replace(optCVC4Rlimit, PartialEvalWork.cvc4Rlimit(work)),
      replace(optCVC5Rlimit, PartialEvalWork.cvc5Rlimit(work))
    )
  }
}
