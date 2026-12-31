/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package evaluators

import inox.collections.*

import codegen._

import inox.utils.UniqueCounter

import cafebabe._
import cafebabe.AbstractByteCodes._
import cafebabe.ByteCodes._
import cafebabe.ClassFileTypes._
import cafebabe.Flags._

import java.lang.reflect.Constructor

import inox.evaluators._
import evaluators._

import scala.util.Try
import scala.jdk.CollectionConverters._
import scala.collection.mutable.{Map => MutableMap}

/** Evaluates expressions by compiling them to bytecode, along with the program, which `unit`
  * compiles. The evaluators of a program share its unit (see [[CodeGenEvaluator.apply]]), whatever
  * their context: model validation creates an evaluator for each solver, and compiling the program
  * again for each of them took most of codegen's time. */
class CodeGenEvaluator(override val program: Program,
                       override val context: inox.Context)
                      (compilationUnit: CompilationUnit)
                      (using override val semantics: program.Semantics)
  extends inox.evaluators.DeterministicEvaluator
     with ChooseSolving { self =>

  val unit: CompilationUnit { val program: self.program.type } = {
    require(compilationUnit.program eq program, "The unit compiles another program")
    compilationUnit.asInstanceOf[CompilationUnit { val program: self.program.type }]
  }

  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}
  import unit.{CompiledExpression, maxSteps, getType, registerType, getChoose, getUninterpreted, getForall,
    jvmToValue, valueToJVM, compileExpression}

  class Monitor(model: program.Model) extends runtime.Monitor {
    private var calls = 0

    def onInvocation(): Unit = {
      if (maxSteps >= 0) {
        if (calls < maxSteps) {
          calls += 1
        } else {
          throw new runtime.CodeGenRuntimeException(s"Maximum number of invocations reached ($maxSteps).")
        }
      }
    }

    def typeParams(params: Array[Int], tps: Array[Int], newTps: Array[Int]): Array[Int] = {
      val tparams = params.toSeq.map(getType(_).asInstanceOf[TypeParameter])
      val static = tps.toSeq.map(getType)
      val newTypes = newTps.toSeq.map(getType)
      val tpMap = (tparams zip newTypes).toOrderedMap
      static.map(tpe => registerType(typeOps.instantiateType(tpe, tpMap))).toArray
    }

    def typeSubstitute(id: Int, closures: Array[AnyRef]): Int = {
      val tpe = getType(id)

      val vars = typeOps.variablesOf(tpe)
      val subst = (vars.toSeq.sortBy(_.id) zip closures.toSeq).map {
        case (v, ref) => v -> jvmToValue(ref, v.getType)
      }.toOrderedMap

      val newType = typeOps.replaceFromSymbols(subst, tpe)
      registerType(newType)
    }

    def keyCount(tpeId: Int): Int =
      typeCardinality(getType(tpeId), ignoreRefinements = true, countFunctions = false).getOrElse(-1)

    def onChooseInvocation(id: Int, tps: Array[Int], inputs: Array[AnyRef]): AnyRef = {
      val (params, tparams, choose) = getChoose(id)

      val newTypes = tps.toSeq.map(getType)
      val tpMap = (tparams zip newTypes).toOrderedMap

      val tpChoose = typeOps.instantiateType(choose, tpMap)

      val realParams = params.map { vd =>
        vd.copy(tpe = typeOps.instantiateType(vd.tpe, tpMap))
      }

      val inputsMap = (realParams zip inputs.toSeq).map {
        case (vd, ref) => vd.toVariable -> jvmToValue(ref, vd.getType)
      }.toOrderedMap

      // The chooses are lifted into functions of their scope (see `inlining.ChooseEncoder`), which
      // the model gives as uninterpreted functions of their parameters (see `InoxEncoder`)
      val res = model.interpretations.get(choose.res.id -> newTypes) match {
        case Some(Lambda(lparams, body)) if lparams.size == realParams.size =>
          val vars = (lparams zip realParams).map { case (lvd, vd) => lvd -> inputsMap(vd.toVariable) }.toOrderedMap
          val subModel = inox.Model(model.program)(vars, model.interpretations)

          eval(body, subModel) match {
            case EvaluationResults.Successful(result) =>
              result
            case EvaluationResults.RuntimeError(msg) =>
              throw new runtime.CodeGenRuntimeException(msg)
            case EvaluationResults.EvaluatorError(msg) =>
              throw new runtime.CodeGenRuntimeException(msg)
          }

        // no interpretation in the model, or not one of the choose's parameters: solve the choose
        case _ =>
          val groundChoose = exprOps.replaceFromSymbols(inputsMap, tpChoose)
          try {
            self.onChooseInvocation(groundChoose.asInstanceOf[Choose], model.interpretations)
          } catch {
            case e: java.lang.RuntimeException =>
              throw new runtime.CodeGenRuntimeException(e.getMessage)
          }
      }


      valueToJVM(res)(using this)
    }

    def onUninterpretedInvocation(id: Int, tps: Array[Int], inputs: Array[AnyRef]): AnyRef = {
      val (tparams, uc) = getUninterpreted(id)

      val newTypes = tps.toSeq.map(getType)
      val tpMap = (tparams zip newTypes).toOrderedMap
      val tpCall = typeOps.instantiateType(uc, tpMap).asInstanceOf[UninterpretedCall]

      val args = (tpCall.args zip inputs.toSeq).map {
        case (arg, ref) => jvmToValue(ref, arg.getType)
      }

      val res = model.interpretations.get(tpCall.id -> tpCall.tps) match {
        case Some(Lambda(params, body)) if params.size == args.size =>
          val subModel = inox.Model(model.program)((params zip args).toOrderedMap, model.interpretations)

          eval(body, subModel) match {
            case EvaluationResults.Successful(result) =>
              result
            case EvaluationResults.RuntimeError(msg) =>
              throw new runtime.CodeGenRuntimeException(msg)
            case EvaluationResults.EvaluatorError(msg) =>
              throw new runtime.CodeGenRuntimeException(msg)
          }

        case _ =>
          throw new runtime.CodeGenRuntimeException(
            s"Cannot call uninterpreted function ${tpCall.id.asString} that the model doesn't define")
      }

      valueToJVM(res)(using this)
    }

    def onForallInvocation(id: Int, tps: Array[Int], inputs: Array[AnyRef]): Boolean = {
      val (tparams, forall) = getForall(id)

      val newTypes = tps.toSeq.map(getType)
      val tpMap = (tparams zip newTypes).toOrderedMap

      val tpForall = typeOps.instantiateType(forall, tpMap)
      val vars = exprOps.variablesOf(tpForall).toSeq.sortBy(_.id.uniqueName)

      val inputsMap = (vars zip inputs.toSeq).map {
        case (v, ref) => v -> jvmToValue(ref, v.getType)
      }.toOrderedMap

      val groundForall = exprOps.replaceFromSymbols(inputsMap, tpForall)

      val BooleanLiteral(res) = (try {
        self.onForallInvocation(groundForall.asInstanceOf[Forall], model.interpretations)
      } catch {
        case e: java.lang.RuntimeException =>
          throw new runtime.CodeGenRuntimeException(e.getMessage)
      }): @unchecked

      res
    }
  }

  def eval(expr: Expr, model: program.Model) = {
    compile(expr, model.vars.toSeq.map(_._1)).map { e =>
      timers.evaluators.codegen.runtime.run { e(model) }
    }.getOrElse(EvaluationResults.EvaluatorError(s"Couldn't compile expression: $expr"))
  }

  private def compileExpr(expr: Expr, args: Seq[ValDef]): Try[CompiledExpression] =
    timers.evaluators.codegen.compilation.run { Try(compileExpression(expr, args)) }

  override def compile(expr: Expr, args: Seq[ValDef]) = {
    compileExpr(expr, args).map(ce => (model: program.Model) => {
      if (args.exists(arg => !model.vars.isDefinedAt(arg))) {
        EvaluationResults.EvaluatorError("Model undefined for free arguments")
      } else try {
        EvaluationResults.Successful(ce.eval(model)(new Monitor(model)))
      } catch {
        case e: ArithmeticException =>
          EvaluationResults.RuntimeError(e.getMessage)

        case e: ArrayIndexOutOfBoundsException =>
          EvaluationResults.RuntimeError(e.getMessage)

        case e: runtime.CodeGenRuntimeException =>
          EvaluationResults.RuntimeError(e.getMessage)

        case e: java.lang.ClassCastException =>
          EvaluationResults.RuntimeError(e.getMessage)

        case e: java.lang.ExceptionInInitializerError =>
          EvaluationResults.RuntimeError(e.getException.getMessage)

        case e: java.lang.StackOverflowError =>
          EvaluationResults.RuntimeError("Stack overflow")

        case e: java.lang.OutOfMemoryError =>
          EvaluationResults.RuntimeError("Out of memory")

        // The JVM rejects, when it loads them, the classes that have a method with more than 64 KB
        // of code. The expression to evaluate is compiled to a single method, whatever its size:
        // `FunctionSplitting` only splits the bodies of the functions.
        case e: java.lang.ClassFormatError =>
          EvaluationResults.EvaluatorError(s"The JVM rejected a generated class: ${e.getMessage}")
      }
    }).recover {
      case t: Throwable =>
        (model: program.Model) => EvaluationResults.EvaluatorError(t.getMessage)
    }.toOption
  }
}

object CodeGenEvaluator {
  /** The program, split into functions that fit in JVM methods, and its bytecode. */
  private[evaluators] final class Compiled(val source: StainlessProgram, ctx: inox.Context) {
    val split = FunctionSplitting(source, size = 5000, slots = 100)
    val unit: CompilationUnit { val program: split.targetProgram.type } =
      new CompilationUnit(split.targetProgram, ctx)(using split.targetProgram.getSemantics)
        .asInstanceOf[CompilationUnit { val program: split.targetProgram.type }]
  }

  def apply(p: StainlessProgram, ctx: inox.Context): DeterministicEvaluator { val program: p.type } = {
    // The evaluators of contexts with the same options share the compiled program. The solvers of a
    // factory have the same options, and only differ in their interrupt managers.
    val compiled = (p.getSemantics match {
      case cache: CodeGenCache => cache.compiled(ctx.options)(new Compiled(p, ctx))
      case _ => new Compiled(p, ctx)
    }).asInstanceOf[Compiled { val source: p.type }]
    import compiled.split

    class Impl(override val program: split.targetProgram.type)
      extends CodeGenEvaluator(program, ctx)(compiled.unit)(using split.targetProgram.getSemantics)

    EncodingEvaluator(p)(split)(new Impl(split.targetProgram))
  }
}

/** Semantics that keep the programs that [[CodeGenEvaluator]] compiled for their program, by the
  * options of the context, so that its evaluators share them. */
trait CodeGenCache { self: inox.Semantics =>
  private val compiledPrograms = MutableOrderedMap[inox.Options, CodeGenEvaluator.Compiled]()

  private[evaluators] def compiled(options: inox.Options)(compile: => CodeGenEvaluator.Compiled): CodeGenEvaluator.Compiled =
    synchronized(compiledPrograms.getOrElseUpdate(options, compile))
}
