/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*


import inox.utils.Position

class ImperativeCodeElimination(override val s: Trees)(override val t: s.type)
                               (using override val context: inox.Context)
  extends oo.CachingPhase
     with SimpleFunctions
     with IdentitySorts
     with oo.IdentityClasses
     with oo.IdentityTypeDefs
     with SimplyCachedFunctions
     with SimplyCachedSorts
     with oo.SimplyCachedClasses {
  import s._

  override protected type TransformerContext = s.Symbols
  override protected def getContext(symbols: s.Symbols) = symbols

  enum FunctionSummary {
    case Untransformed(fid: Identifier)
    case Transformed(fid: Identifier)
  }

  override protected def extractFunction(symbols: s.Symbols, fd: s.FunDef): (t.FunDef, FunctionSummary) = {
    import symbols.{given, _}
    import exprOps._
    import exprOps.{ replaceKeepPositions => replace }
    val outerFd = fd
    /* varsInScope refers to variable declared in the same level scope.
     * Typically, when entering a nested function body, the scope should be
     * reset to empty */
    case class State(
      parent: FunDef,
      varsInScope: Set[Variable],
      localsMapping: Map[Identifier, (LocalFunDef, Seq[Variable])]
    ) {
      def withVar(vd: ValDef) = copy(varsInScope = varsInScope + vd.toVariable)
      def withLocal(id: Identifier, fd: LocalFunDef, vars: Seq[Variable]) =
        copy(localsMapping = localsMapping + (id -> (fd, vars)))
    }

    //return a "scope" consisting of purely functional code that defines potentially needed
    //new variables (val, not var) and a mapping for each modified variable (var, not val :) )
    //to their new name defined in the scope. The first returned valued is the value of the expression
    //that should be introduced as such in the returned scope (the val already refers to the new names)
    def toFunction(expr: Expr)(using state: State): (Expr, Expr => Expr, Map[Variable, Variable]) = {
      import state._

      val (res, scope, fun) = (expr match {
        case LetVar(vd, e, b) =>
          val newVd = vd.freshen.copy(tpe = transformPureType(vd.tpe))
          val (rhsVal, rhsScope, rhsFun) = toFunction(e)
          val (bodyRes, bodyScope, bodyFun) = toFunction(b)(using state.withVar(vd))
          val newSubst = rhsFun + (vd.toVariable -> newVd.toVariable)
          val scope = (body: Expr) => rhsScope(Let(newVd, rhsVal, replaceFromSymbols(newSubst, bodyScope(body))).copiedFrom(expr))
          (bodyRes, scope, newSubst ++ bodyFun)

        case Assignment(v, e) =>
          assert(varsInScope.contains(v), s"varsInScope should contain ${v.asString}")
          val newVd = v.toVal.freshen.copy(tpe = transformPureType(v.tpe))
          val (rhsVal, rhsScope, rhsFun) = toFunction(e)
          val scope = (body: Expr) => rhsScope(Let(newVd, rhsVal, body).copiedFrom(expr))
          (UnitLiteral(), scope, rhsFun + (v -> newVd.toVariable))

        case Snapshot(e) => toFunction(e)
        case FreshCopy(e) => toFunction(e)

        case ite @ IfExpr(cond, tExpr, eExpr) =>
          val (cRes, cScope, cFun) = toFunction(cond)
          val (tRes, tScope, tFun) = toFunction(tExpr)
          val (eRes, eScope, eFun) = toFunction(eExpr)

          val modifiedVars: Seq[Variable] = (tFun.keySet ++ eFun.keySet).toOrderedSet.intersect(varsInScope).toSeq.sortBy(_.id)
          val res = ValDef.fresh("res", ite.getType)
          val freshVars = modifiedVars.map(_.freshen)
          val freshResultVars = modifiedVars.map(_.freshen)
          val newResultType = typeOps.replaceFromSymbols(modifiedVars.zip(freshResultVars).toOrderedMap, res.tpe)
          val iteType = sigmaTypeWrap(freshResultVars.map(_.toVal), newResultType)

          val thenVal = tupleWrap(modifiedVars.map(v => tFun.getOrElse(v, v)) :+ tRes)
          val elseVal = tupleWrap(modifiedVars.map(v => eFun.getOrElse(v, v)) :+ eRes)
          val iteExpr = IfExpr(cRes, replaceFromSymbols(cFun, tScope(thenVal)), replaceFromSymbols(cFun, eScope(elseVal))).copiedFrom(ite)
          val scope = (body: Expr) => {
            val tupleVd = ValDef.fresh("t", iteType)
            cScope(Let(tupleVd, iteExpr, Let(
              res,
              tupleSelect(tupleVd.toVariable, modifiedVars.length + 1, modifiedVars.nonEmpty),
              freshVars.zipWithIndex.foldLeft(body)((b, p) =>
                Let(p._1.toVal, tupleSelect(tupleVd.toVariable, p._2 + 1, true), b)
              ))
            ).copiedFrom(expr))
          }

          (res.toVariable, scope, cFun ++ (modifiedVars zip freshVars))

        case m @ MatchExpr(scrut, cses) =>
          val csesRhs = cses.map(_.rhs) //we can ignore pattern, and the guard is required to be pure
          val (csesRes, csesScope, csesFun) = csesRhs.map(toFunction).unzip3
          val (scrutRes, scrutScope, scrutFun) = toFunction(scrut)

          val modifiedVars: Seq[Variable] = csesFun.flatMap(_.keySet).toOrderedSet.intersect(varsInScope).toSeq.sortBy(_.id)
          val res = ValDef.fresh("res", m.getType).setPos(m)
          val freshVars = modifiedVars.map(_.freshen)
          val freshResultVars = modifiedVars.map(_.freshen)
          val newResultType = typeOps.replaceFromSymbols(modifiedVars.zip(freshResultVars).toOrderedMap, res.tpe)
          val matchType = sigmaTypeWrap(freshResultVars.map(_.toVal), newResultType)

          val csesVals = csesRes.zip(csesFun).map {
            case (cRes, cFun) => tupleWrap(modifiedVars.map(v => cFun.getOrElse(v, v)) ++ Seq(cRes))
          }

          val newRhs = csesVals.zip(csesScope).map {
            case (cVal, cScope) => replace(scrutFun, cScope(cVal))
          }

          val matchE = MatchExpr(scrutRes, cses.zip(newRhs).map {
            case (mc @ MatchCase(pat, guard, _), newRhs) =>
              //guard need to update ids (substitution of new names, and new fundef)
              //but wont have side effects
              MatchCase(pat, guard.map { g =>
                val (resGuard, scopeGuard, _) = toFunction(g)
                replaceFromSymbols(scrutFun, scopeGuard(resGuard))
              }, newRhs).copiedFrom(mc)
          }).copiedFrom(m)

          val scope = (body: Expr) => {
            val tupleVd = ValDef.fresh("t", matchType)
            scrutScope(
              Let(tupleVd, matchE,
                Let(res, tupleSelect(tupleVd.toVariable, freshVars.length + 1, freshVars.nonEmpty),
                  freshVars.zipWithIndex.foldLeft(body)((b, p) =>
                    Let(p._1.toVal, tupleSelect(tupleVd.toVariable, p._2 + 1, true), b)
                  )
                )
              )
            )
          }

          (res.toVariable, scope, scrutFun ++ (modifiedVars zip freshVars))

        case Block(Seq(), expr) =>
          toFunction(expr)

        case bl @ Block(exprs, expr) =>
          val (_, scope, fun) = toFunctionArguments0(exprs) {
            (rVal, scopedBody, pos) =>
              Let(
                ValDef.fresh("tmp", rVal.getType).setPos(pos),
                rVal,
                scopedBody
              ).setPos(pos)
          }
          val (lastRes, lastScope, lastFun) = toFunction(expr)
          val finalFun = fun ++ lastFun
          (
            replaceFromSymbols(finalFun, lastRes),
            (body: Expr) => scope(replaceFromSymbols(fun, lastScope(body)).setPos(expr)),
            finalFun
          )

        //pure expression (that could still contain side effects as a subexpression) (evaluation order is from left to right)
        case Let(vd, e, b) =>
          val newVd = vd.copy(tpe = transformPureType(vd.tpe))
          val (bindRes, bindScope, bindFun) = toFunction(e)
          val (bodyRes, bodyScope, bodyFun) = toFunction(b)
          val newBidFun = bindFun + (vd.toVariable -> newVd.toVariable)
          (
            bodyRes,
            (b2: Expr) => bindScope(Let(newVd, bindRes, replaceFromSymbols(newBidFun, bodyScope(b2))).copiedFrom(expr)),
            newBidFun ++ bodyFun
          )

        //a function invocation can update variables in scope.
        case alr @ ApplyLetRec(id, tparams, tpe, tps, args) if localsMapping contains id =>
          val (fd, modifiedVars0) = localsMapping(id)
          val (recArgs, argScope, argFun) = toFunctionArguments(args)
          // There may be local function call in the arguments that modify the modified vars.
          // As such, ensure we get the up-to-date modified vars
          val modifiedVars = modifiedVars0.map(v => argFun.getOrElse(v, v))
          val freshVars = modifiedVars.map(_.freshen)
          val freshResultVars = modifiedVars.map(_.freshen)
          val newToType = typeOps.replaceFromSymbols(modifiedVars.zip(freshResultVars).toOrderedMap, tpe.to)
          val newReturnType = sigmaTypeWrap(freshResultVars.map(_.toVal), newToType)
          val newInvoc = ApplyLetRec(id, fd.tparams.map(_.tp),
            FunctionType(tpe.from ++ modifiedVars.map(_.getType), newReturnType).copiedFrom(tpe),
            tps, recArgs ++ modifiedVars
          ).setPos(alr)

          val tmpTuple = ValDef.fresh("t", newInvoc.getType)

          val scope = (body: Expr) => {
            argScope(Let(tmpTuple, newInvoc,
              freshVars.zipWithIndex.foldRight(body) { case ((v, i), b) =>
                Let(v.toVal, TupleSelect(tmpTuple.toVariable, i + 1), b)
              }
            ))
          }

          (TupleSelect(tmpTuple.toVariable, freshVars.length + 1), scope, argFun ++ (modifiedVars0 zip freshVars) ++ (modifiedVars zip freshVars))

        case LetRec(Seq(fd), b) =>
          val inner = Inner(fd)
          // TODO(gsps): Migrate to new specs API
          val (specs, body) = deconstructSpecs(inner.fullBody)

          def fdWithoutSideEffects = {
            val newBody = body.map { bd =>
              val (fdRes, fdScope, _) = toFunction(bd)
              fdScope(fdRes)
            }
            val allParams = outerFd.params ++ state.localsMapping.values.flatMap(_._1.params) ++ fd.params
            val newSpecs = specs.map(rewriteSpecs(allParams, _))
            val newReturnType = transformPureType(inner.returnType)
            val newFd = inner.copy(fullBody = reconstructSpecs(newSpecs, newBody, newReturnType), returnType = newReturnType)
            val (bodyRes, bodyScope, bodyFun) = toFunction(b)
            (bodyRes, (b2: Expr) => LetRec(Seq(newFd.toLocal), bodyScope(b2)).setPos(fd).copiedFrom(expr), bodyFun)
          }

          body match {
            case Some(bd) =>
              //we take any vars in scope needed (even for read only).
              //if read only, we only need to capture it without returning, but
              //returning it simplifies the code (more consistent) and should
              //not have a big impact on performance
              val modifiedVars: Seq[Variable] = {
                val freeVars = variablesOf(inner.fullBody)
                val transitiveVars = collect[Variable] {
                  case ApplyLetRec(id, _, _, _, _) =>
                    state.localsMapping.get(id).map(_._2.toOrderedSet).getOrElse(OrderedSet())
                  case _ => OrderedSet()
                } (inner.fullBody)

                (freeVars ++ transitiveVars).intersect(state.varsInScope).toSeq.sortBy(_.id)
              }

              if (modifiedVars.isEmpty) fdWithoutSideEffects else {
                val freshVars: Seq[Variable] = modifiedVars.map(_.freshen)
                val newParams: Seq[ValDef] = inner.params ++ freshVars.map(_.toVal)

                def mkRecState(fresh: Seq[Variable]): State = {
                  assert(modifiedVars.corresponds(fresh)((m, f) => m.getType == f.getType))
                  val map = modifiedVars.zip(fresh).toOrderedMap
                  State(state.parent, OrderedSet(),
                    state.localsMapping.map { case (v, (fd, mvs)) =>
                      (v, (fd, mvs.map(v => map.getOrElse(v, v))))
                    } + (fd.id -> (fd, fresh)))
                }

                def recHelper(body: Expr,
                              // This map is used by the postcondition rewriting to replace the result variable
                              // of the ensuring clause to its freshened couter-part
                              extraVarReplace: Map[Variable, Expr],
                              // Set to true only for the postcondition, as we want to not rewrite `old` expression
                              // found in the body of the function so that we can catch these invalid uses in ImperativeCleanup
                              rewriteOldExpr: Boolean)
                             (bodyWrapper: (Expr, Seq[Variable]) => Expr): (Expr, Expr => Expr, Seq[Variable]) = {
                  assert(extraVarReplace.keySet.intersect(modifiedVars.toOrderedSet).isEmpty)
                  val freshVarDecls: Seq[Variable] = modifiedVars.map(_.freshen)
                  val rewritingMap: Map[Variable, Variable] = modifiedVars.zip(freshVarDecls).toOrderedMap

                  val freshBody = postMap {
                    case Assignment(v, e) => rewritingMap.get(v).map(nv => Assignment(nv, e))
                    case v: Variable => rewritingMap.get(v).orElse(extraVarReplace.get(v))
                    case Old(v: Variable) if rewriteOldExpr =>
                      if (freshVarDecls.contains(v)) Some(freshVars(freshVarDecls.indexOf(v)))
                      else Some(v) // This case occurs if `v` is not mutated by the function, in which case old(v) = v
                    case _ => None
                  } (body)
                  val wrappedBody = bodyWrapper(freshBody, freshVarDecls)

                  val (res, scope, fun) = toFunction(wrappedBody)(using mkRecState(freshVarDecls))

                  (res, scope, freshVarDecls.map(fun))
                }

                val (fdRes, fdScope, fdDecls) = recHelper(bd, OrderedMap.empty, rewriteOldExpr = false) {
                  case (freshBody, freshVarDecls) =>
                    freshVars.zip(freshVarDecls).foldLeft(freshBody) {
                      (body, p) => LetVar(p._2.toVal, p._1, body)
                    }
                }
                val newRes = Tuple(fdDecls :+ fdRes)
                val newBody = fdScope(newRes)
                val freshResultVars = modifiedVars.map(_.freshen)
                val newBasicType = typeOps.replaceFromSymbols(modifiedVars.zip(freshResultVars).toOrderedMap, transformPureType(inner.returnType))
                val newReturnType = sigmaTypeWrap(freshResultVars.map(_.toVal), newBasicType)

                val newSpecs = specs.map {
                  case spec @ Postcondition(post @ Lambda(Seq(res), postBody)) =>
                    /*
                    Essentially translates:
                      (res: (T1, T2, ..., R)) => {
                        // ...
                        pureFnCapturingModifiedVars
                        // ...
                      }
                    (where R is the result type of the function in question, and T1, T2, ... the types of the modified vars)
                    into:
                      (res: (T1, T2, ..., R)) => {
                        val modVar1 = res._1
                        val modVar2 = res._2
                        // ...
                        pureFnCapturingModifiedVars(modVar1, modVar2, ...)
                        // ...
                      }
                    */
                    val newRes = ValDef(res.id.freshen, newReturnType)
                    val (pcRes, pcScope, _) = recHelper(
                      postBody,
                      OrderedMap(res.toVariable -> TupleSelect(newRes.toVariable, modifiedVars.length + 1)),
                      rewriteOldExpr = true
                    ) {
                      case (freshBody, freshVarDecls) =>
                        freshVarDecls.zipWithIndex.foldLeft(freshBody) {
                          case (body, (vr, ix)) => LetVar(vr.toVal, TupleSelect(newRes.toVariable, ix + 1), body)
                        }
                    }
                    Postcondition(Lambda(Seq(newRes), pcScope(pcRes)).copiedFrom(post)).setPos(spec)

                  case spec => spec.transform { cond =>
                    val (res, scope, _) = toFunction(cond)
                    val scoped = scope(res)
                    replaceFromSymbols((modifiedVars zip freshVars).toOrderedMap, scoped)
                  }
                }

                val newFd = inner.copy(
                  params = newParams,
                  fullBody = reconstructSpecs(newSpecs, Some(newBody), newReturnType),
                  returnType = newReturnType
                )

                val (bodyRes, bodyScope, bodyFun) = toFunction(b)(using state.withLocal(fd.id, fd, modifiedVars))
                (bodyRes, (b2: Expr) => LetRec(Seq(newFd.toLocal), bodyScope(b2)).copiedFrom(expr), bodyFun)
              }

            case None => fdWithoutSideEffects
          }

        //TODO: no support for true mutual recursion
        case lr @ LetRec(fds, b) =>
          if (fds.isEmpty)
            toFunction(b)
          else
            toFunction(LetRec(Seq(fds.head), LetRec(fds.tail, b).copiedFrom(lr)).copiedFrom(lr))

        //TODO: handle vars in scope, just like LetRec
        case ld @ Lambda(params, body) =>
          val (bodyVal, bodyScope, bodyFun) = toFunction(body)
          (Lambda(params, bodyScope(bodyVal)).copiedFrom(ld), (e: Expr) => e, OrderedMap())

        case f @ Forall(params, body) =>
          // Recall that Forall cannot mutate variables from the scope
          val (bodyVal, bodyScope, bodyFun) = toFunction(body)
          (Forall(params, bodyScope(bodyVal)).copiedFrom(f), (e: Expr) => e, OrderedMap())

        case c @ Choose(res, pred) =>
          //Recall that Choose cannot mutate variables from the scope
          val (predVal, predScope, predFun) = toFunction(pred)
          (Choose(res, predScope(predVal)).copiedFrom(c), (e: Expr) => e, OrderedMap())

        // The operands of `&&`, `||` and `==>` cannot mutate variables from the scope (see EffectsChecker), and
        // are evaluated in their own scope. A variable that an operand binds again (as a call to a local function
        // that reads it does) is bound in the operand only, and has the same value as before.
        case and @ And(exprs) =>
          val results = exprs.map(toFunction)
          (And(results.map(r => r._2(r._1))).setPos(and), (e: Expr) => e, OrderedMap())

        case or @ Or(exprs) =>
          val results = exprs.map(toFunction)
          (Or(results.map(r => r._2(r._1))).setPos(or), (e: Expr) => e, OrderedMap())

        case i @ Implies(lhs, rhs) =>
          val (lVal, lScope, lFun) = toFunction(lhs)
          val (rVal, rScope, rFun) = toFunction(rhs)
          (Implies(lScope(lVal), rScope(rVal)).setPos(i), (e: Expr) => e, OrderedMap())

        //TODO: this should be handled properly by the Operator case, but there seems to be a subtle bug in the way Let's are lifted
        //      which leads to Assert refering to the wrong value of a var in some cases.
        case a @ Assert(cond, msg, body) =>
          val (condVal, condScope, condFun) = toFunction(cond)
          val (bodyRes, bodyScope, bodyFun) = toFunction(body)
          val scope = (body: Expr) => condScope(Assert(condVal, msg, replaceFromSymbols(condFun, bodyScope(body))).copiedFrom(a))
          (bodyRes, scope, condFun ++ bodyFun)

        //TODO: same as the assert case
        case a @ Assume(cond, body) =>
          val (condVal, condScope, condFun) = toFunction(cond)
          val (bodyRes, bodyScope, bodyFun) = toFunction(body)
          val scope = (body: Expr) => condScope(Assume(condVal, replaceFromSymbols(condFun, bodyScope(body))).copiedFrom(a))
          (bodyRes, scope, condFun ++ bodyFun)

        case aio @ AsInstanceOf(e, tpe) =>
          val newTpe = transformPureType(tpe)
          val (eRes, eScope, eFun) = toFunction(e)
          (AsInstanceOf(eRes, newTpe).copiedFrom(aio), eScope, eFun)

        case io @ IsInstanceOf(e, tpe) =>
          val newTpe = transformPureType(tpe)
          val (eRes, eScope, eFun) = toFunction(e)
          (IsInstanceOf(eRes, newTpe).copiedFrom(io), eScope, eFun)

        case n @ Operator(args, recons) =>
          foldArguments(args)(recons(_).setPos(n))
      }): (Expr, Expr => Expr, Map[Variable, Variable])

      (res.ensurePos(expr.getPos), scope, fun)
    }

    def foldArguments(args: Seq[Expr])(recons: Seq[Expr] => Expr)(using State): (Expr, Expr => Expr, Map[Variable, Variable]) = {
      val (res, scope, fun) = toFunctionArguments(args)
      (recons(res), scope, fun)
    }

    def toFunctionArguments(args: Seq[Expr])(using State): (Seq[Expr], Expr => Expr, Map[Variable, Variable]) =
      toFunctionArguments0(args)((_, e, _) => e)

    def toFunctionArguments0(args: Seq[Expr])(scopeExpr: (Expr, Expr, Position) => Expr)(using State): (Seq[Expr], Expr => Expr, Map[Variable, Variable]) = {
      val rec = args.map(toFunction)
      val funScan = rec.scanLeft(OrderedMap.empty[Variable, Variable])(_ ++ _._3)
      val scope = rec.zip(funScan.init).foldRight(identity[Expr]) {
        case (((rarg, argScope, _), accFun), accScope) =>
          (body: Expr) => {
            val scopedBody = accScope(body)
            val decorated = scopeExpr(rarg, scopedBody, body.getPos)
            val scopedDecorated = argScope(decorated)
            replaceFromSymbols(accFun, scopedDecorated)
          }
      }
      (rec.map(_._1), scope, funScan.last)
    }

    def transformPureExpr(expr: Expr)(using state: State): Expr = {
      import state._
      exprOps.postMap {
        case alr @ ApplyLetRec(id, tparams, tpe, tps, args) if localsMapping contains id =>
          val (fd, modifiedVars) = localsMapping(id)
          val freshVars = modifiedVars.map(_.freshen)
          val newBasicType = typeOps.replaceFromSymbols(modifiedVars.zip(freshVars).toOrderedMap, tpe.to)
          val newReturnType = sigmaTypeWrap(freshVars.map(_.toVal), newBasicType)
          val newInvoc = ApplyLetRec(
            id,
            fd.tparams.map(_.tp),
            FunctionType(tpe.from ++ modifiedVars.map(_.getType), newReturnType).copiedFrom(tpe),
            tps,
            args ++ modifiedVars
          ).setPos(alr)
          Some(TupleSelect(newInvoc, modifiedVars.length + 1).setPos(alr))
        case _ => None
      }(expr)
    }

    /* Adjusts references to local functions that were transformed inside of refinement types.
     */
    def transformPureType(tpe: Type)(using state: State): Type = {
      s.typeOps.postMap {
        case rt @ RefinementType(rv, pred) =>
          val newPred = transformPureExpr(pred)
          if (newPred ne pred) Some(RefinementType(rv, newPred).copiedFrom(rt))
          else None
        case _ => None
      }(tpe)
    }

    def requireRewriting(expr: Expr) = expr match {
      case (e: Block) => true
      case (e: Assignment) => true
      case (e: LetVar) => true
      case (e: Old) => true
      case (e: Snapshot) => true
      case (e: FreshCopy) => true
      case _ => false
    }

    // NOTE: We assume that lets wrapping specs require no rewriting
    def rewriteSpecs(fdparams: Seq[ValDef], spec: Specification)(using State): Specification = {
      def toFn(expr: Expr): Expr = {
        val (res, scope, _) = toFunction(expr)
        scope(res)
      }
      spec match {
        case Postcondition(ld @ Lambda(params, body)) =>
          // Remove `Old` trees for function parameters on which no effect occurred
          val newBody = replaceSingle(
            fdparams.map(vd => Old(vd.toVariable) -> vd.toVariable).toOrderedMap,
            body
          )
          Postcondition(Lambda(params, toFn(newBody)).copiedFrom(ld)).setPos(spec)

        case spec => spec.transform(toFn)
      }
    }

    if (exprOps.exists(requireRewriting)(fd.fullBody)) {
      given State = State(fd, OrderedSet(), OrderedMap())
      def topLevelRewrite(expr: Expr): Expr = {
        val (res, scope, _) = toFunction(expr)
        scope(res)
      }

      val specced = BodyWithSpecs(fd.fullBody)

      val newSpecced = specced.copy(
        specs = specced.specs.map(rewriteSpecs(fd.params, _)),
        body = topLevelRewrite(specced.body)
      )

      (fd.copy(fullBody = newSpecced.reconstructed), FunctionSummary.Transformed(fd.id))
    } else {
      (fd, FunctionSummary.Untransformed(fd.id))
    }
  }

  override protected type SortSummary = Unit
  override protected type ClassSummary = Unit

  override protected def combineSummaries(allSummaries: AllSummaries): ExtractionSummary = {
    val affectedFns = allSummaries.fnsSummary.collect { case FunctionSummary.Transformed(fid) => fid }
    ExtractionSummary.Leaf(ImperativeCodeElimination)(ImperativeCodeElimination.SummaryData(affectedFns.toOrderedSet))
  }
}

object ImperativeCodeElimination extends ExtractionPipelineCreator {
  case class SummaryData(affectedFns: Set[Identifier] = OrderedSet.empty) {
    def ++(other: SummaryData): SummaryData = SummaryData(affectedFns ++ other.affectedFns)
    def hasRun: Boolean = affectedFns.nonEmpty
  }
  override val name: String = "ImperativeCodeElimination"

  def apply(trees: Trees)(using inox.Context): ExtractionPipeline {
    val s: trees.type
    val t: trees.type
  } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends ImperativeCodeElimination(s)(t)
    new Impl(trees, trees)
  }
}
