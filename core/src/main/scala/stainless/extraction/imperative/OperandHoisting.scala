/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

/** A call with an effectful argument and an element passed at an index that may change. */
class EffectfulIndexedCallException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "an argument of this call has side effects, while a collection element passed to it is indexed by a value that may change -- " +
    "bind the arguments to variables before the call")

/** Turns the matches of mutable type into `if` chains, and binds to fresh variables the operands that `AssignmentRewrite` needs to name:
 * the conditions of `if`s that are neither immutable nor class tests of variables that keep their object, so that branches start from
 * a known heap, and the arguments, receivers, indices and keys that the refreshes designate.
 */
class OperandHoisting(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
  extends oo.SimplePhase
     with SimplyCachedFunctions
     with IdentitySorts
     with oo.SimplyCachedClasses
     with oo.SimplyCachedTypeDefs
     with CallResults { self =>
  import s._

  override protected def getContext(syms: s.Symbols) = new TransformerContext(self.s, self.t)(using syms)

  /** Hoists the bodies and the specifications of the functions of `symbols`. */
  protected class TransformerContext(override val s: self.s.type, override val t: s.type)
                                    (using symbols: s.Symbols)
    extends oo.ConcreteTreeTransformer(s, t) {

    override def transform(fd: s.FunDef): t.FunDef = {
      val (specs, bodyOpt) = exprOps.deconstructSpecs(fd.fullBody)
      val hoistedBody = bodyOpt.map(new Hoister().transform)
      val hoistedSpecs = specs.map(_.transform(e => new Hoister().transform(e)))

      val hoistedFullBody = exprOps.reconstructSpecs(hoistedSpecs, hoistedBody, fd.returnType)

      super.transform(fd.copy(fullBody = hoistedFullBody).copiedFrom(fd))
    }

    /** Hoists the operands to name out of each expression, up to the nearest binding, assignment or block statement. */
    class Hoister extends ConcreteOOSelfTreeTransformer {
      /** `expr`, to run after the hoisted `bindings`. */
      private case class Hoisted(bindings: Seq[(ValDef, Expr)], expr: Expr) {
        /** The same bindings, with `f` applied to the expression. */
        def map(f: Expr => Expr): Hoisted = copy(expr = f(expr))

        /** The expression under its bindings. */
        def toExpr: Expr = bindings.foldRight(expr) { case ((vd, value), body) =>
          Let(vd, value, body).copiedFrom(value)
        }
      }

      override def transform(e: Expr): Expr = hoist(e).toExpr

      /** `e`, with the operands it names hoisted. */
      private def hoist(e: Expr): Hoisted = e match {
        case e @ Let(_, value @ (_: FunctionInvocation | _: ApplyLetRec | _: Application), rest) if CallResult.isWithin(rest) && changingIndices(value).nonEmpty =>
          Hoisted(Seq.empty, hoistIndexedCall(e))

        case Let(vd, value, body) =>
          Hoisted(Seq.empty, hoist(value).map(Let(vd, _, transform(body)).copiedFrom(e)).toExpr)

        case LetVar(vd, value, body) =>
          Hoisted(Seq.empty, hoist(value).map(LetVar(vd, _, transform(body)).copiedFrom(e)).toExpr)

        case Block(statements, last) =>
          Hoisted(Seq.empty, transformBlock(statements, last))

        case Assignment(v, value) =>
          hoist(value).map(Assignment(v, _).copiedFrom(e))

        case e @ (_: IfExpr | _: MatchExpr) if !symbols.containsMutableType(e) =>
          Hoisted(Seq.empty, super.transform(e))

        case e: IfExpr =>
          hoistIf(e)

        case e: MatchExpr =>
          hoistMatch(e)

        case call @ (_: FunctionInvocation | _: ApplyLetRec) if needsArgumentBindings(call) =>
          val Operator(args, rebuild) = call: @unchecked
          val hoistedArgs = args.map(hoistArgument)

          Hoisted(hoistedArgs.flatMap(_.bindings), rebuild(hoistedArgs.map(_.expr)).copiedFrom(call))

        case FieldAssignment(obj, selector, value) if exprOps.hasEffect(value) =>
          val receiver = bind(obj, "receiver")
          val assigned = bind(value, "value")

          Hoisted(receiver.bindings ++ assigned.bindings, FieldAssignment(receiver.expr, selector, assigned.expr).copiedFrom(e))

        case FieldAssignment(obj, selector, value) =>
          hoistPath(obj).map(FieldAssignment(_, selector, transform(value)).copiedFrom(e))

        case ArrayUpdate(array, index, value) =>
          hoistUpdate(array, index, "index")((receiver, hoistedIndex) => ArrayUpdate(receiver, hoistedIndex, transform(value)).copiedFrom(e))

        case MutableMapUpdate(map, key, value) =>
          hoistUpdate(map, key, "key")((receiver, hoistedKey) => MutableMapUpdate(receiver, hoistedKey, transform(value)).copiedFrom(e))

        case ArraySelect(array, index) =>
          hoistAccess(array, index, "array", "index")((hoistedArray, hoistedIndex) => ArraySelect(hoistedArray, hoistedIndex).copiedFrom(e))

        case ArrayUpdated(array, index, value) =>
          hoistAccess(array, index, "array", "index")((hoistedArray, hoistedIndex) => ArrayUpdated(hoistedArray, hoistedIndex, transform(value)).copiedFrom(e))

        case MutableMapUpdated(map, key, value) =>
          hoistAccess(map, key, "map", "key")((hoistedMap, hoistedKey) => MutableMapUpdated(hoistedMap, hoistedKey, transform(value)).copiedFrom(e))

        case MutableMapApply(map, key) =>
          hoistAccess(map, key, "map", "key")((hoistedMap, hoistedKey) => MutableMapApply(hoistedMap, hoistedKey).copiedFrom(e))

        case _: ClassSelector | _: TupleSelect | _: ArrayLength =>
          val exprOps.Deconstructor(owner +: rest, rebuild) = e: @unchecked

          hoist(owner).map(hoistedOwner => rebuild(hoistedOwner +: rest).copiedFrom(e))

        case _ =>
          Hoisted(Seq.empty, super.transform(e))
      }

      /** The block of `statements` and `last`, each statement after its own hoisted bindings. */
      private def transformBlock(statements: Seq[Expr], last: Expr): Expr = {
        def prepend(statement: Expr, rest: Expr): Expr = rest match {
          case Block(restStatements, restLast) => Block(statement +: restStatements, restLast).copiedFrom(statement)
          case _ => Block(Seq(statement), rest).copiedFrom(statement)
        }

        statements match {
          case Seq() => transform(last)
          case statement +: rest => hoist(statement).map(prepend(_, transformBlock(rest, last))).toExpr
        }
      }

      /** Whether `e` only tests the class of variables that keep their object. */
      private def isClassTest(e: Expr): Boolean = e match {
        case IsInstanceOf(v: Variable, _) => !v.flags.contains(IsVar)
        case IsConstructor(v: Variable, _) => !v.flags.contains(IsVar)
        case Not(inner) => isClassTest(inner)
        case And(exprs) => exprs.forall(isClassTest)
        case Or(exprs) => exprs.forall(isClassTest)
        case _ => false
      }

      /** The `if` `e`, its condition bound to a fresh variable unless it is immutable or a class test. */
      private def hoistIf(e: IfExpr): Hoisted = {
        if (symbols.isImmutableExpression(e.cond) || isClassTest(e.cond)) {
          return Hoisted(Seq.empty, IfExpr(transform(e.cond), transform(e.thenn), transform(e.elze)).copiedFrom(e))
        }

        bind(e.cond, "cond").map(cond => IfExpr(cond, transform(e.thenn), transform(e.elze)).copiedFrom(e))
      }

      /** The match `e` as an `if` chain over its cases, its scrutinee bound to a fresh variable unless it is one. */
      private def hoistMatch(e: MatchExpr): Hoisted = {
        def bindScrutinee(scrutinee: Expr): Hoisted = scrutinee match {
          case v: Variable => Hoisted(Seq.empty, v)
          case _ => bind(scrutinee, "scrut")
        }

        def bindPatternBinders(scrutinee: Expr, matchCase: MatchCase, body: Expr): Expr = {
          val bindings = symbols.mapForPattern(scrutinee, matchCase.pattern)
          bindings.values.foreach(exprOps.preTraversal(_.ensurePos(matchCase.getPos)))

          bindings.foldRight(body) { case ((binder, value), rest) =>
            Let(binder, value, rest).copiedFrom(body)
          }
        }

        def caseCondition(scrutinee: Expr, matchCase: MatchCase): Expr = {
          val patternTest = exprOps.freshenLocals(symbols.conditionForPattern[Path](scrutinee, matchCase.pattern).toClause)

          matchCase.optGuard match {
            case Some(guard) =>
              val boundGuard = bindPatternBinders(scrutinee, matchCase, guard)

              and(patternTest, exprOps.freshenLocals(boundGuard))
            case None =>
              patternTest
          }
        }

        val scrutinee = bindScrutinee(e.scrutinee)

        val exhaustivenessError: Expr = Error(e.getType, "match exhaustiveness").copiedFrom(e)
        val ifChain = e.cases.foldRight(exhaustivenessError) { (matchCase, elze) =>
          val body = bindPatternBinders(scrutinee.expr, matchCase, matchCase.rhs)

          IfExpr(caseCondition(scrutinee.expr, matchCase), body, elze).copiedFrom(matchCase)
        }

        val hoistedChain = hoist(ifChain)

        Hoisted(scrutinee.bindings ++ hoistedChain.bindings, hoistedChain.expr)
      }

      /** The binding `e` of a call result, the indices and keys that the call reads and that may change bound before it, and the write backs that follow rebound to them. */
      private def hoistIndexedCall(e: Let): Expr = {
        val Let(vd, value, rest) = e
        val Operator(args, _) = value: @unchecked

        if (args.exists(exprOps.hasEffect)) {
          throw EffectfulIndexedCallException(value)
        }

        val indexVariables = changingIndices(value).toSeq.map(index => index -> ValDef.fresh("index", index.getType).copiedFrom(index))
        val withIndexVariables = exprOps.postMap(index => indexVariables.collectFirst { case (`index`, variable) => variable.toVariable.copiedFrom(index) })

        val rebindWriteBacks = exprOps.postMap {
          case assignment @ Assignment(v, annotated @ Annotated(written, flags)) if exprOps.variablesOf(written).exists(_.id == vd.id) =>
            val reboundFlags = flags.map(flag => ParameterWriteBack.location(flag).fold(flag)(location => ParameterWriteBack.flag(withIndexVariables(location))))

            Some(Assignment(v, Annotated(withIndexVariables(written), reboundFlags).copiedFrom(annotated)).copiedFrom(assignment))

          case _ =>
            None
        }

        val indexBindings = indexVariables.map { case (index, variable) => variable -> transform(index) }
        val boundLet = transform(Let(vd, withIndexVariables(value), rebindWriteBacks(rest)).copiedFrom(e))

        Hoisted(indexBindings, boundLet).toExpr
      }

      /** The indices and keys read in `e` that may change while `e` runs. */
      private def changingIndices(e: Expr): Set[Expr] = exprOps.collect[Expr] {
        case ArraySelect(_, index) if !symbols.isImmutableExpression(index) => OrderedSet(index)
        case MutableMapApply(_, key) if !symbols.isImmutableExpression(key) => OrderedSet(key)
        case _ => OrderedSet.empty
      }(e)

      /** Whether the call `call` passes an argument of mutable type or with effects. */
      private def needsArgumentBindings(call: Expr): Boolean = {
        val Operator(args, _) = call: @unchecked

        args.exists(arg => symbols.isMutableType(arg.getType) || exprOps.hasEffect(arg))
      }

      /** The argument `argument`, bound unless it is of mutable type or immutable. */
      private def hoistArgument(argument: Expr): Hoisted = {
        if (symbols.isMutableType(argument.getType)) {
          return Hoisted(Seq.empty, transform(argument))
        }

        bindUnlessImmutable(argument, "argument")
      }

      /** Binds what is not a variable or a selection in the receiver `e`, with its indices. */
      private def hoistPath(e: Expr): Hoisted = e match {
        case v: Variable =>
          Hoisted(Seq.empty, v)

        case _: ClassSelector | _: TupleSelect | _: AsInstanceOf | _: Annotated =>
          val exprOps.Deconstructor(owner +: rest, rebuild) = e: @unchecked

          hoistPath(owner).map(hoistedOwner => rebuild(hoistedOwner +: rest).copiedFrom(e))

        case ArraySelect(owner, index) =>
          val hoistedOwner = hoistPath(owner)
          val hoistedIndex = bindUnlessImmutable(index, "index")

          Hoisted(hoistedOwner.bindings ++ hoistedIndex.bindings, ArraySelect(hoistedOwner.expr, hoistedIndex.expr).copiedFrom(e))

        case MutableMapApply(owner, key) =>
          val hoistedOwner = hoistPath(owner)
          val hoistedKey = bindUnlessImmutable(key, "key")

          Hoisted(hoistedOwner.bindings ++ hoistedKey.bindings, MutableMapApply(hoistedOwner.expr, hoistedKey.expr).copiedFrom(e))

        case _ =>
          bind(e, "receiver")
      }

      /** The update `rebuild(receiver, index)` of `collection` at `index`, with the receiver path and the index bound. */
      private def hoistUpdate(collection: Expr, index: Expr, indexName: String)(rebuild: (Expr, Expr) => Expr): Hoisted = {
        val receiver = hoistPath(collection)
        val hoistedIndex = bindUnlessImmutable(index, indexName)

        Hoisted(receiver.bindings ++ hoistedIndex.bindings, rebuild(receiver.expr, hoistedIndex.expr))
      }

      /** The access `rebuild(collection, index)`, with the index bound, and the collection too when the index is. */
      private def hoistAccess(collection: Expr, index: Expr, collectionName: String, indexName: String)(rebuild: (Expr, Expr) => Expr): Hoisted = {
        def hoistCollection: Hoisted = {
          if (symbols.isImmutableExpression(index)) {
            return hoist(collection)
          }

          bindUnlessImmutable(collection, collectionName)
        }

        val hoistedCollection = hoistCollection
        val hoistedIndex = bindUnlessImmutable(index, indexName)

        Hoisted(hoistedCollection.bindings ++ hoistedIndex.bindings, rebuild(hoistedCollection.expr, hoistedIndex.expr))
      }

      /** `e` bound to a fresh variable named after `name`, unless it is immutable. */
      private def bindUnlessImmutable(e: Expr, name: String): Hoisted = {
        if (symbols.isImmutableExpression(e)) {
          return Hoisted(Seq.empty, e)
        }

        bind(e, name)
      }

      /** `e` bound to a fresh variable named after `name`, after the operands `e` hoists. */
      private def bind(e: Expr, name: String): Hoisted = {
        val vd = ValDef.fresh(name, e.getType).copiedFrom(e)
        val hoisted = hoist(e)

        Hoisted(hoisted.bindings :+ (vd -> hoisted.expr), vd.toVariable)
      }
    }
  }
}

object OperandHoisting extends ExtractionPipelineCreator {
  override val name: String = "OperandHoisting"

  /** The phase over the trees `trees`. */
  def apply(trees: Trees)(using inox.Context): ExtractionPipeline {
    val s: trees.type
    val t: trees.type
  } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends OperandHoisting(s)(t)

    new Impl(trees, trees)
  }
}
