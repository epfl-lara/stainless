/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package termination

import scala.collection.mutable.LinkedHashMap
import scala.collection.mutable.LinkedHashSet
import scala.collection.immutable.VectorMap

import scala.collection.mutable.{Map => MutableMap, Set => MutableSet, ListBuffer}

import trees._
import inox._

/** A context-insensitive, field-sensitive control-flow analysis that computes
  * the closures that are passed to call backs of given function.
  */
class CICFA(val program: Program { val trees: Trees }, val context: inox.Context) {
  import context.{given, _}
  import program._
  import program.trees._
  import program.symbols.{given, _}
  import program.trees.exprOps._

  sealed abstract class Function {
    def body: Expr

    override def equals(that: Any): Boolean = (this, that) match {
      case (n1: NamedFunction, n2: NamedFunction)   => n1.fd == n2.fd
      case (l1: LambdaFunction, l2: LambdaFunction) => l1.lambda == l2.lambda
      case _                                        => false
    }

    override def hashCode: Int = this match {
      case n: NamedFunction  => n.fd.hashCode
      case l: LambdaFunction => l.lambda.hashCode
    }

    override def toString: String = this match {
      case n: NamedFunction  => n.fd.id.asString
      case l: LambdaFunction => l.lambda.asString
    }
  }

  implicit class NamedFunction(val fd: FunDef) extends Function {
    def body: Expr = fd.fullBody
  }

  implicit class LambdaFunction(val lambda: Lambda) extends Function {
    def body: Expr = lambda.body
  }

  // Abstract values and closures
  sealed abstract class AbsValue
  case class Closure(lam: Lambda) extends AbsValue
  sealed abstract class AbsObj extends AbsValue {
    val argvars: Seq[Variable]
  }
  // the argvars in the object are more like addresses and may not
  // correspond to variables in the program (they are considered escaping)
  case class ConsObject(adt: ADT, argvars: Seq[Variable]) extends AbsObj
  case class TupleObject(tp: Tuple, argvars: Seq[Variable]) extends AbsObj
  case object External extends AbsValue

  // mapping from a set of live variables to their value
  case class AbsEnv(store: Map[Variable, Set[AbsValue]]) {
    // checks if this >= AbsElem
    def greaterEquals(other: AbsEnv): Boolean = other.store.forall {
      case (k, v) => store.contains(k) && other.store(k).subsetOf(store(k))
    }

    def join(other: AbsEnv): AbsEnv =
      AbsEnv((store.orderedKeySet ++ other.store.orderedKeySet).map { k =>
        k -> (store.getOrElse(k, OrderedSet.empty) ++ other.store.getOrElse(k, OrderedSet.empty))
      }.toVectorMap)

    // this is a disjoint union, where only the new keys that
    // are found are added to the map (this likely to be efficient)
    def ++(other: AbsEnv): AbsEnv = {
      AbsEnv(store ++ (other.store.iterator.filter(p => !(store contains p._1))))
    }

    def +(entry: (Variable, Set[AbsValue])): AbsEnv = {
      AbsEnv(store + entry)
    }

    override def toString = {
      store.map { case (k, v) => s"$k-->$v" }.mkString("\n")
    }
  }

  private val emptyEnv = AbsEnv(VectorMap())

  /** A helper function for combining multiple abstract values */
  private def flatten(envs: Seq[AbsEnv]): AbsEnv = envs.foldLeft(emptyEnv)(_ `join` _)

  case class Summary(in: AbsEnv, out: AbsEnv, ret: Set[AbsValue])

  private val cache: MutableMap[Identifier, Analysis] = LinkedHashMap.empty
  def analyze(id: Identifier): Analysis =
    cache.getOrElseUpdate(id, timers.termination.cfa.run {
      new Analysis(id)
    })

  class Analysis(id: Identifier) {
    val fd = getFunction(id)

    private val seen: MutableSet[Function] = LinkedHashSet.empty

    // summary of each function
    private val tabulation: MutableMap[Function, Summary] = LinkedHashMap.empty

    // initialize summaries to identity function from bot to empty
    // for the current function, initialize it to External
    private def getTabulation(fun: Function): Summary =
      tabulation.getOrElseUpdate(
        fun, {
          Summary(
            fun match {
              case n: NamedFunction =>
                if (id == n.fd.id)
                  AbsEnv(n.fd.fd.params.map(vd => vd.toVariable -> OrderedSet[AbsValue](External)).toVectorMap)
                else AbsEnv(n.fd.params.map(vd => vd.toVariable -> OrderedSet[AbsValue]()).toVectorMap)

              case l: LambdaFunction =>
                AbsEnv(l.lambda.params.map(vd => vd.toVariable -> OrderedSet[AbsValue]()).toVectorMap)
            },
            emptyEnv,
            OrderedSet()
          )
        }
      )

    // a mapping from ADTs to argvars (used to represent arguments of each ADT creation by a fresh variable)
    private val objectsMap: MutableMap[Expr, AbsObj] = LinkedHashMap.empty
    private def getOrCreateObject(objExpr: Expr): AbsObj =
      objectsMap.getOrElseUpdate(objExpr, objExpr match {
        case adt: ADT  => ConsObject(adt, freshVars(adt.args.size))
        case tp: Tuple => TupleObject(tp, freshVars(tp.exprs.size))
      })

    // set of lambdas that are applied
    private val appliedLambdas: MutableSet[Lambda] = LinkedHashSet.empty

    // set of lambdas that are passed to a call back (so in principle like
    // applied lambdas in the absence of information about the caller)
    private val externallyEscapingLambdas: MutableSet[Lambda] = LinkedHashSet.empty

    private def recordPassedLambdas(args: Set[AbsValue], env: AbsEnv): Unit = {
      externallyEscapingLambdas ++= passedLambdas(args, env)
    }

    private def passedLambdas(vals: Set[AbsValue], env: AbsEnv): Set[Lambda] = vals.flatMap {
      case Closure(lam) =>
        variablesOf(lam).flatMap { v =>
          passedLambdas(env.store(v), env)
        }.toOrderedSet + lam
      case _ => OrderedSet[Lambda]()
    }

    private def freshVars(size: Int) = (1 to size).map(i => Variable.fresh("arg" + i, Untyped, true)).toSeq

    // iteratively process functions from the worklist.
    // (a) at every direct function call, join the arguments passed in with the `in` fact in the summary
    //       -- if the join results in a greater value, add the function back to the worklist
    // (b) use the summary in the tabulation to complete the intra-procedural analysis
    // (c) Update the caller information on seeing a function call.
    // (d) if the return value of the function is found to be different from the return value in the tabulation
    //       -- update the entry in the tabulation to a the new value
    //       -- add all callers of the function to the worklist
    // Repeat this until a fix point is reached

    // initialize callers to empty sets
    private val callers: MutableMap[Function, MutableSet[Function]] = LinkedHashMap.empty
    private def getCallers(fun: Function): MutableSet[Function] =
      callers.getOrElseUpdate(fun, LinkedHashSet.empty)

    private val creator: MutableMap[Lambda, Function] = LinkedHashMap.empty
    private def createdBy(lambda: Function, fun: Function): Boolean = lambda match {
      case f: LambdaFunction =>
        creator.get(f.lambda) match {
          case Some(`fun`)              => true
          case Some(f2: LambdaFunction) => createdBy(f2.lambda, fun)
          case _                        => false
        }
      case _ => false
    }

    private val escapingVars: MutableSet[Variable] = LinkedHashSet.empty

    val worklist = new ListBuffer[Function]()
    worklist += fd

    // the order of traversal is very important here, so using a custom traversal
    private def rec(e: Expr, in: AbsEnv)(using current: Function): (Set[AbsValue], AbsEnv) = e match {
      case Let(vd, v, body) =>
        val (res, escenv) = rec(v, in)
        val (bres, bescenv) = rec(body, AbsEnv(in.store + (vd.toVariable -> res)) `join` escenv)
        (bres, escenv `join` bescenv)

      case Application(callee, args) =>
        val (targets, escenv) = rec(callee, in)
        val absres = args.map(rec(_, in))
        val absargs = absres.map(_._1)
        val argescenv = flatten(absres.map(_._2))

        val resabs = targets.map {
          case Closure(lam) =>
            getCallers(lam) += current

            // record that the lambda is applied
            appliedLambdas += lam

            assert(lam.params.size == absargs.size)
            // We only keep abstract values that are compatible with the lambda's type
            val absargsFilt = lam.params.zip(absargs).map {
              case (vd, absarg) => absarg.filter {
                case Closure(lam) => isSubtypeOf(lam.getType, vd.getType)
                case ConsObject(adt, _) => isSubtypeOf(adt.getType, vd.getType)
                case TupleObject(tp, _) => isSubtypeOf(tp.getType, vd.getType)
                case External => true
              }
            }

            // create a new store with mapping for arguments and escaping variables
            val argstore = in.store.view.filterKeys(escapingVars).toVectorMap ++
              (lam.params.map(_.toVariable) zip absargsFilt) ++
              escenv.store ++
              argescenv.store
            val argenv = AbsEnv(argstore)

            val currSummary = getTabulation(lam)
            if (!seen(lam) || !currSummary.in.greaterEquals(argenv)) {
              val join = currSummary.in.join(argenv)
              // here the input state has changed, so we need to reanalyze the callee
              // (if it is not already scheduled to be analyzed)
              if (!worklist.contains(lam))
                worklist += lam
              // update the in fact of the summary
              tabulation.update(lam, Summary(join, currSummary.out, currSummary.ret))
            }

            // use the out fact as a temporary result
            (currSummary.ret, currSummary.out)
          case _ =>
            // record all lambdas passed to external calls
            recordPassedLambdas(absargs.flatten[AbsValue].toOrderedSet, in)
            // invoking an external lambda will result in another external lambda
            (OrderedSet(External), emptyEnv)
        }
        val resval = resabs.foldLeft(OrderedSet[AbsValue]()) { case (acc, (resvals, _)) => acc ++ resvals }
        val resesc = argescenv `join` flatten(resabs.map(_._2).toSeq)
        (resval, resesc)

      case lam @ Lambda(args, body) =>
        creator(lam) = current
        val capvars = variablesOf(lam)
        escapingVars ++= capvars // make all captured variables as escaping
        val currSummary = getTabulation(lam)
        val capenv = AbsEnv(in.store.view.filterKeys(capvars).toVectorMap)
        if (!currSummary.in.greaterEquals(capenv)) {
          val join = currSummary.in.join(capenv)
          tabulation.update(lam, Summary(join, currSummary.out, currSummary.ret))
        }
        (OrderedSet(Closure(lam)), AbsEnv(in.store.view.filterKeys(capvars).toVectorMap))

      case fi @ FunctionInvocation(_, _, args) =>
        val fd = fi.tfd.fd
        // update the callers info
        getCallers(fd) += current
        // (a) join the arguments passed in with the `in` fact in the summary.
        //     If the join results in a greater value, add the function back to the worklist.
        val absres = args.map(rec(_, in))
        val absargs = absres.map(_._1)
        val argesc = flatten(absres.map(_._2))
        val newenv = in ++ argesc
        val argstore = newenv.store.view.filterKeys(escapingVars).toVectorMap ++
          (fd.params.map(_.toVariable) zip absargs)
        val argenv = AbsEnv(argstore)

        val currSummary = getTabulation(fd)
        if (!seen(fd) || !currSummary.in.greaterEquals(argenv)) {
          val join = currSummary.in.join(argenv)
          // here the input state has changed, so we need to reanalyze the callee
          // (if it is not already scheduled to be analyzed)
          if (!worklist.contains(fd))
            worklist += fd
          // update the in fact of the summary
          tabulation.update(fd, Summary(join, currSummary.out, currSummary.ret))
        }
        // use the out fact as a temporary result
        (currSummary.ret, argesc `join` currSummary.out)

      case adt @ ADT(id, tps, args) =>
        val absres = args.map(rec(_, in))
        val absargs = absres.map(_._1)
        val argesc = flatten(absres.map(_._2))
        // create a new object
        val obj = getOrCreateObject(adt)
        // make all argument variables escaping as they represent addresses that could be live across functions
        escapingVars ++= obj.argvars
        // construct an escaping environment
        val esc = (obj.argvars zip absargs).toVectorMap ++ argesc.store
        (OrderedSet(obj), AbsEnv(esc))

      case sel @ ADTSelector(adtExpr, selector) =>
        val (absAdts, esc) = rec(adtExpr, in)
        val store = in.store ++ esc.store
        val resvals: Set[AbsValue] = absAdts.flatMap {
          case ConsObject(cons, argvars) if cons.id == sel.constructor.id =>
            val selarg = argvars(sel.selectorIndex)
            store.getOrElse(selarg, OrderedSet())

          // here, we are dereferencing an external ADT and hence should be external
          case External => OrderedSet(External: AbsValue)

          // these are type incompatible entries
          case _ => OrderedSet[AbsValue]()
        }
        (resvals, esc)

      case tp @ Tuple(args) =>
        val absres = args.map(rec(_, in))
        val absargs = absres.map(_._1)
        val argesc = flatten(absres.map(_._2))
        // create a new object
        val obj = getOrCreateObject(tp)
        // make all argument variables escaping as they represent addresses that could be live across functions
        escapingVars ++= obj.argvars
        // construct an escaping environment
        val esc = (obj.argvars zip absargs).toVectorMap ++ argesc.store
        (OrderedSet(obj), AbsEnv(esc))

      case TupleSelect(tp, index) =>
        val (absTups, esc) = rec(tp, in)
        val store = in.store ++ esc.store
        val resvals: Set[AbsValue] = absTups.flatMap {
          case TupleObject(_, argvars) =>
            val selarg = argvars(index - 1)
            store.getOrElse(selarg, OrderedSet())

          // here, we are dereferencing an external Tuple and hence should be external
          case External => OrderedSet(External: AbsValue)

          // these are type incompatible entries
          case _ => OrderedSet[AbsValue]()
        }
        (resvals, esc)

      case IfExpr(cond, th, el) =>
        val (_, condesc) = rec(cond, in)
        val Seq((tval, tesc), (eval, eesc)) = Seq(th, el).map(ie => rec(ie, in))
        (tval ++ eval, condesc `join` tesc `join` eesc)

      case MatchExpr(scrut, cases) =>
        import Path.{CloseBound, Condition}
        var resenv: AbsEnv = emptyEnv
        val absres = for (cse <- cases) yield {
          val patCond = conditionForPattern[Path](scrut, cse.pattern, includeBinders = true)
          val realCond = patCond `withConds` cse.optGuard.toSeq
          val rhsIn = realCond.elements.foldLeft(in) {
            case (in, CloseBound(vd, e)) =>
              val (res, resc) = rec(e, in)
              resenv = resenv `join` resc
              AbsEnv(in.store + (vd.toVariable -> res))
            case (in, Condition(cond)) =>
              val (res, resc) = rec(cond, in)
              resenv = resenv `join` resc
              in
            // Note that case pattern paths can't contain open bounds.
            case _ => scala.sys.error("Should never happen")
          }
          rec(cse.rhs, rhsIn)
        }
        (absres.flatMap(_._1).toOrderedSet, resenv `join` flatten(absres.map(_._2)))

      case v: Variable =>
        (in.store.getOrElse(v, OrderedSet()), emptyEnv)

      case Ensuring(body, Lambda(Seq(resvd), pred)) =>
        val (resb, escb) = rec(body, in)
        // this will record some calls made via contracts
        // we can ignore its result value and escaping set as it cannot be used
        rec(pred, in + (resvd.toVariable -> resb))
        (resb, escb)

      case Require(pred, body) =>
        // pred cannot have an escaping set
        rec(pred, in)
        rec(body, in)

      case Assert(pred, _, body) =>
        // pred cannot have an escaping set
        rec(pred, in)
        rec(body, in)

      case Annotated(e, _) => rec(e, in)

      case NoTree(_) => (OrderedSet(), emptyEnv)

      case Operator(args, op) =>
        // every other operator will just add more esc sets and its return values cannot contain closures
        val absres = args.map(rec(_, in))
        (OrderedSet(), flatten(absres.map(_._2)))
      // TODO: need to handle sets and maps
    }

    while (!worklist.isEmpty) {
      val fun = worklist.remove(0)
      seen += fun

      val oldSummary = getTabulation(fun)

      val (newret, newesc) = rec(fun.body, oldSummary.in)(using fun)

      // if the return value of the function is found to be different from the return value in the tabulation:
      // (a) update the entry in the tabulation to a the new value
      // (b) add all callers of the function to the worklist
      if (!newret.subsetOf(oldSummary.ret) || !oldSummary.out.greaterEquals(newesc)) {
        // update summary
        tabulation.update(fun, Summary(oldSummary.in, newesc, newret))
        // reanalyze all clients with the new summary
        val newcallers = getCallers(fun).filterNot(worklist.contains)
        worklist ++= newcallers

        val escaping: Set[Lambda] = {
          val seen: MutableSet[AbsValue] = LinkedHashSet.empty
          val lambdas: MutableSet[Lambda] = LinkedHashSet.empty

          def rec(in: AbsValue): Unit = if (!seen(in)) {
            seen += in
            in match {
              case Closure(lam) => lambdas += lam
              case ConsObject(_, vars) =>
                for (v <- vars; value <- newesc.store.getOrElse(v, OrderedSet.empty)) rec(value)
              case TupleObject(_, vars) =>
                for (v <- vars; value <- newesc.store.getOrElse(v, OrderedSet.empty)) rec(value)
              case External =>
            }
          }

          for (in <- newret) rec(in)
          lambdas.toOrderedSet.filterNot(worklist contains _)
        }

        if (fun == (fd: Function) || createdBy(fun, fd)) {
          // Register escaping lambda arguments as potentially containing external functions
          for (lambda <- escaping) {
            val currSummary = getTabulation(lambda)
            val newEnv = AbsEnv(lambda.params.map(vd => vd.toVariable -> OrderedSet(External: AbsValue)).toVectorMap)
            tabulation.update(lambda, Summary(currSummary.in.join(newEnv), currSummary.out, currSummary.ret))
          }

          worklist ++= escaping.map(lam => lam: Function).filterNot(worklist.contains)
        }
      }
    }

    private val allEscaping: Set[Lambda] = externallyEscapingLambdas.toOrderedSet.flatMap { (l: Lambda) =>
      var llams = OrderedSet(l)
      var callees = OrderedSet[Identifier]()

      exprOps.postTraversal {
        case nl: Lambda                   => llams += nl
        case FunctionInvocation(id, _, _) => callees += id
        case _                            =>
      }(l.body)

      callees.foreach { cid =>
        val fd = getFunction(cid)
        (transitiveCallees(fd) + fd).foreach { tc =>
          exprOps.postTraversal {
            case nl: Lambda => llams += nl
            case _          =>
          }(tc.fullBody)
        }
      }

      llams
    }

    def isApplied(l: Lambda): Boolean = appliedLambdas(l) || allEscaping(l)
  }
}
