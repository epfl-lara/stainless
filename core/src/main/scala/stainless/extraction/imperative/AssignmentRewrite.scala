/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

/** A lambda that captures a variable the function reassigns or refreshes. */
class StaleCaptureException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this lambda captures a variable that is reassigned or refreshed in the function -- after imperative elimination the lambda would see a stale value")

/** A refresh of a variable the body does not declare. */
class UnknownVariableException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "a refresh targets a variable that is not declared in the function body -- this indicates a gap in AssignmentRewrite's analysis")

/** A refresh of a parameter that the function does not mutate, so that the change would not reach its caller. */
class UnmutatedParameterException(tree: inox.ast.Trees#Tree, parameter: String) extends AliasingRewriteException(tree,
  "this mutation also changes a parameter through an alias, but the function does not mutate that parameter, so its caller would not see the change",
  Seq(s"`$parameter` holds an object this mutation changes"))

/** A refresh under a branch condition that is out of scope. */
class ConditionOutOfScopeException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutation affects an alias only under a branch condition that is no longer in scope here " +
    "(e.g. the condition of an `if` nested in another branch), so AssignmentRewrite cannot refresh it")

/** A refresh or assertion on an index or key that is out of scope. */
class KeyOutOfScopeException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutation affects an alias stored in a collection under an index or key that is no longer in scope here, " +
    "so AssignmentRewrite cannot refresh it")

/** A mutation whose aliases cannot be refreshed definitely, for the reasons `facts` gives. */
class AmbiguousAliasException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "this mutation may or may not affect another live alias, so AssignmentRewrite cannot refresh it definitely", facts)

/** A call whose argument holds objects reachable from outside it, for the reasons `facts` gives. */
class InnerAliasException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "an object inside this call's argument is also reachable from outside the argument -- the callee may mutate or replace it, so its outside aliases cannot be refreshed definitely", facts)

/** An element indexed by a variable going out of scope while still reachable, for the reasons `facts` gives. */
class DanglingIndexException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "this collection element is indexed by a variable that goes out of scope while the element is still reachable", facts)

trait AssignmentRewrites extends HeapApproximationAnalyses {
  import s._

  /** Makes `holder` take `value` again after a mutation, when `condition` holds. */
  case class Refresh(holder: Variable, value: Expr, condition: Expr)

  /** A variable followed by the steps of a selection such as `x.f(i)._1`. */
  case class VariablePath(root: Variable, accessors: Seq[HeapAccessor]) {
    /** Whether `dependency` is exactly this path. */
    def isPathOf(dependency: HeapTargetDependency): Boolean =
      dependency.variable == root.id && dependency.accessors == accessors

    /** Whether `dependency` starts with this path. */
    def isPrefixOf(dependency: HeapTargetDependency): Boolean =
      dependency.variable == root.id && dependency.accessors.startsWith(accessors)
  }

  object VariablePath {
    /** The path of the selection `e`, which must start at a variable. */
    def of(e: Expr): VariablePath = HeapAccessor.fromExpression(e) match {
      case (root: Variable, accessors) => VariablePath(root, accessors)
      case _ => throw UnrebuildableValueException(e)
    }
  }

  /** What the rewrite knows at an expression: the analysis of the function it is in, the variables the body declares, those in
   * scope with their declarations, the calls whose results variables in scope hold, those of these variables a write back reads, the
   * calls of the body whose results a write back reads, and the reads of elements already checked where they were first met.
   */
  case class RewriteContext(
    analysis: HeapApproximationAnalysis,
    declared: Set[Identifier],
    writingCalls: Set[ExpressionID],
    scope: Map[Identifier, ValDef],
    resultCalls: Map[Identifier, ProgramPoint],
    pendingResults: Set[Identifier],
    checkedReads: Set[ExpressionID]
  ) {
    /** The context in the function whose full body is `fullBody`: its own analysis when it has one, with `params` in scope. */
    def withFunction(fullBody: Expr, params: Seq[ValDef]): RewriteContext = {
      val functionAnalysis = exprOps.deconstructSpecs(fullBody)._2
        .flatMap(body => analysis.functions.get(ExpressionID(body)))
        .fold(analysis)(_.analysis)

      copy(analysis = functionAnalysis, scope = scope ++ params.map(vd => vd.id -> vd))
    }

    /** The context in `rest`, where `vd` holds `value`: the call `value` is, and whether a write back of `rest` reads its result. */
    def withBinding(vd: ValDef, value: Expr, rest: Expr): RewriteContext = {
      val call = value match {
        case _: FunctionInvocation | _: ApplyLetRec | _: Application => analysis.graph.points.get(ExpressionID(value))
        case _ => None
      }

      val isPending = RewriteContext.isWrittenBack(vd, rest)

      copy(
        scope = scope + (vd.id -> vd),
        resultCalls = call.fold(resultCalls)(point => resultCalls + (vd.id -> point)),
        pendingResults = if (isPending) pendingResults + vd.id else pendingResults
      )
    }

    /** The context where the reads `reads` are already checked. */
    def withCheckedReads(reads: Seq[Expr]): RewriteContext =
      copy(checkedReads = checkedReads ++ reads.map(ExpressionID(_)))

    /** Whether the call `e` has its result read by a write back, so that it writes into its arguments. */
    def isWritingCall(e: Expr): Boolean =
      writingCalls(ExpressionID(e))

    /** Whether `e` is a program point of the analysis. */
    def isAnalyzed(e: Expr): Boolean =
      analysis.graph.points.contains(ExpressionID(e))

    /** The heap at `e`, when `e` is a program point that the analysis reaches. */
    def resolveHeapAt(e: Expr): Option[HeapPointApproximation] =
      analysis.heapAt.get(ExpressionID(e))

    /** The variable `identifier`, which must be in scope at `tree`. */
    def resolveVariable(tree: Expr, identifier: Identifier): Variable =
      scope.get(identifier)
        .map(_.toVariable)
        .getOrElse(throw UnknownVariableException(tree))

    /** Whether `e` mentions a variable of the body that is not in scope. */
    def isOutOfScope(e: Expr): Boolean =
      exprOps.variablesOf(e).exists(variable => declared(variable.id) && !scope.contains(variable.id))
  }

  object RewriteContext {
    /** The context at the start of `body`, analyzed by `analysis`: its parameters in scope. */
    def initial(analysis: HeapApproximationAnalysis, body: Expr): RewriteContext = {
      val declared = exprOps.collect[Identifier] {
        case Let(vd, _, _) => OrderedSet(vd.id)
        case LetVar(vd, _, _) => OrderedSet(vd.id)
        case Lambda(params, _) => params.map(_.id).toOrderedSet
        case _ => OrderedSet.empty
      }(body)

      val writingCalls = exprOps.collect[ExpressionID] {
        case Let(vd, call @ (_: FunctionInvocation | _: ApplyLetRec | _: Application), rest) if isWrittenBack(vd, rest) => OrderedSet(ExpressionID(call))
        case _ => OrderedSet.empty
      }(body)

      RewriteContext(analysis, declared, writingCalls, analysis.graph.parameters.map(vd => vd.id -> vd).toOrderedMap, OrderedMap.empty, OrderedSet.empty, OrderedSet.empty)
    }

    private def isWrittenBack(vd: ValDef, rest: Expr): Boolean = exprOps.exists {
      case writeBack @ ParameterWriteBack(_) =>
        exprOps.exists {
          case result @ CallResult() => exprOps.variablesOf(result).exists(_.id == vd.id)
          case _ => false
        }(writeBack.value)

      case _ =>
        false
    }(rest)
  }

  /** Rewrites `body` from its heap `analysis`, in two passes. `transformAssignment` makes the refreshes of each mutation, write back
   * and call that mutates a capture follow it, and each update, first read of an element and call assert the distinct indices it relies
   * on. `transformDeclaration` then makes each variable assigned a `var`.
   */
  class AssignmentRewriter(body: Expr, analysis: HeapApproximationAnalysis)(using symbols: Symbols) {
    private lazy val capturedMutations: Map[Identifier, Set[Identifier]] = analysis.functionAnalyses
      .collect { case function: LocalFunctionAnalysis => function.definition.fd.id -> function.resolveCapturedMutations }
      .toOrderedMap
      .withDefaultValue(OrderedSet.empty)

    /** `body` rewritten, after rejecting the lambdas that capture a variable it assigns or refreshes. */
    def rewrite(): Expr = {
      val assigned = transformAssignment(RewriteContext.initial(analysis, body), body)
      val promoted = exprOps.collect[Identifier] {
        case Assignment(v, _) => OrderedSet(v.id)
        case _ => OrderedSet.empty
      }(assigned)

      ensureLambdaCaptures(promoted)

      transformDeclaration(promoted, assigned)
    }

    /** Rejects a lambda, other than a postcondition, that captures a variable assigned in `body` or promoted to a `var`.
     *
     *  A promoted variable is accepted when the lambda only reads its `val` fields of immutable type: a refresh
     *  rebuilds the mutated parts of its object, so these fields have the same value in the lambda's stale copy.
     *  An assigned variable is always rejected, as it may then denote another object.
     */
    private def ensureLambdaCaptures(promoted: Set[Identifier]): Unit = {
      // Whether `lambdaBody` uses `id` only to read its `val` fields of immutable type
      def onlyReadsImmutableFields(lambdaBody: Expr, id: Identifier): Boolean = {
        def rec(e: Expr): Boolean = e match {
          case cs @ ClassSelector(v: Variable, _) if v.id == id =>
            cs.field.exists(f => !f.flags.contains(IsVar) && !symbols.isMutableType(f.tpe))
          case v: Variable => v.id != id
          case Operator(es, _) => es.forall(rec)
        }
        rec(lambdaBody)
      }

      val assigned = exprOps.collect[Identifier] {
        case Assignment(v, _) => OrderedSet(v.id)
        case _ => OrderedSet.empty
      }(body)

      val postconditions = exprOps.collect[ExpressionID] {
        case Ensuring(_, postcondition) => OrderedSet(ExpressionID(postcondition))
        case _ => OrderedSet.empty
      }(body)

      exprOps.preTraversal {
        case lambda @ Lambda(params, lambdaBody) if !postconditions(ExpressionID(lambda)) =>
          val captured = exprOps.variablesOf(lambdaBody).map(_.id) -- params.map(_.id)

          if (captured.exists(id => assigned(id) || (promoted(id) && !onlyReadsImmutableFields(lambdaBody, id)))) {
            throw StaleCaptureException(lambda)
          }

        case _ =>
      }(body)
    }

    private def transformAssignment(context: RewriteContext, e: Expr): Expr = {
      def transformChildren(e: Expr): Expr = {
        val exprOps.Deconstructor(children, builder) = e: @unchecked

        builder(children.map(transformAssignment(context, _))).copiedFrom(e)
      }

      def refreshed(e: Expr, refreshes: Seq[Refresh], within: RewriteContext): Expr =
        transformAssignment(within, Block(refreshes.map(refreshStatement(context, e, _)), UnitLiteral().copiedFrom(e)).copiedFrom(e))

      def asserted(e: Expr, assertions: Seq[Expr], rest: Expr): Expr =
        assertions.foldRight(rest)(withAssertion(context, e, _, _))

      def transformWriteBack(e: Assignment): Expr = (e, context.resolveHeapAt(e)) match {
        case (ParameterWriteBack(target), Some(heap)) => refreshed(e, writeBackRefreshes(context, e, heap, target), context)
        case (ParameterWriteBack(_), None) if context.isAnalyzed(e) => refreshed(e, Seq.empty, context)
        case _ => transformChildren(e)
      }

      def readIndicesOf(read: Expr, collection: Expr, index: Expr): Seq[(Expr, Expr)] = {
        if (!symbols.isMutableType(read.getType) || context.checkedReads(ExpressionID(read))) {
          return Seq.empty
        }

        context.resolveHeapAt(read).toSeq.flatMap(readIndices(context, read, _, collection, index))
      }

      def readIndicesAt(e: Expr): Seq[(Expr, Expr)] = e match {
        case read: ArraySelect => readIndicesOf(read, read.array, read.index)
        case read: MutableMapApply => readIndicesOf(read, read.map, read.key)
        case _ => Seq.empty
      }

      def transformRead(e: Expr): Expr =
        asserted(e, distinctAssertions(e, readIndicesAt(e)), transformChildren(e))

      def transformMutation(e: Expr, receiver: Expr, accessor: HeapAccessor, value: Expr, writtenIndices: Seq[(Expr, Expr)]): Expr = {
        val heap = context.resolveHeapAt(e)

        if (heap.isEmpty && !context.isAnalyzed(e)) {
          return transformChildren(e)
        }

        val reads = exprOps.collectPreorder[Expr] {
          case read @ (_: ArraySelect | _: MutableMapApply) => Seq(read)
          case _ => Seq.empty
        }(receiver)
        val assertions = distinctAssertions(e, reads.flatMap(readIndicesAt) ++ writtenIndices)
        val refreshes = heap.toSeq.flatMap(mutationRefreshes(context, e, _, receiver, accessor, value))

        asserted(e, assertions, refreshed(e, refreshes, context.withCheckedReads(reads)))
      }

      def transformFieldAssignment(e: FieldAssignment): Expr =
        transformMutation(e, e.obj, FieldAccessor(e.selector), e.value, Seq.empty)

      def transformArrayUpdate(e: ArrayUpdate): Expr =
        transformMutation(e, e.array, ElementAccessor(e.index), e.value, context.resolveHeapAt(e).toSeq.flatMap(updateIndices(context, _, e.array, e.index)))

      def transformMutableMapUpdate(e: MutableMapUpdate): Expr =
        transformMutation(e, e.map, ElementAccessor(e.key), e.value, context.resolveHeapAt(e).toSeq.flatMap(updateIndices(context, _, e.map, e.key)))

      def transformApplyLetRec(e: ApplyLetRec): Expr = {
        val heap = context.resolveHeapAt(e)
        val assertions = heap.toSeq.filter(_ => context.isWritingCall(e) || capturedMutations(e.id).nonEmpty).flatMap(callAssertions(context, e, _, e.args))
        val called = heap match {
          case Some(heap) if capturedMutations(e.id).nonEmpty =>
            val result = ValDef.fresh("result", e.getType).copiedFrom(e)
            val statements = captureRefreshes(context, e, heap).map(refreshStatement(context, e, _))

            Let(result, transformChildren(e), transformAssignment(context, Block(statements, result.toVariable).copiedFrom(e))).copiedFrom(e)

          case _ =>
            transformChildren(e)
        }

        asserted(e, assertions, called)
      }

      def transformAnnotated(e: Annotated): Expr = {
        if (!e.flags.exists(flag => ParameterWriteBack.location(flag).isDefined || flag == ParameterCopy.flag)) {
          return transformChildren(e)
        }

        Annotated(transformAssignment(context, e.body), e.flags.filter(flag => ParameterWriteBack.location(flag).isEmpty && flag != ParameterCopy.flag)).copiedFrom(e)
      }

      e match {
        case Let(vd, value, rest) =>
          Let(vd, transformAssignment(context, value), transformAssignment(context.withBinding(vd, value, rest), rest)).copiedFrom(e)

        case LetVar(vd, value, rest) =>
          LetVar(vd, transformAssignment(context, value), transformAssignment(context.withBinding(vd, value, rest), rest)).copiedFrom(e)

        case Lambda(params, lambdaBody) =>
          Lambda(params, transformAssignment(context.withFunction(lambdaBody, params), lambdaBody)).copiedFrom(e)

        case LetRec(fds, rest) =>
          val transformedFds = fds.map(fd => fd.copy(fullBody = transformAssignment(context.withFunction(fd.fullBody, fd.params), fd.fullBody)))

          LetRec(transformedFds, transformAssignment(context, rest)).copiedFrom(e)

        case e: Assignment => transformWriteBack(e)
        case e: FieldAssignment => transformFieldAssignment(e)
        case e: ArrayUpdate => transformArrayUpdate(e)
        case e: MutableMapUpdate => transformMutableMapUpdate(e)
        case e: ArraySelect => transformRead(e)
        case e: MutableMapApply => transformRead(e)
        case e: ApplyLetRec => transformApplyLetRec(e)
        case e: FunctionInvocation if context.isWritingCall(e) => asserted(e, context.resolveHeapAt(e).toSeq.flatMap(callAssertions(context, e, _, e.args)), transformChildren(e))
        case e: Application if context.isWritingCall(e) => asserted(e, context.resolveHeapAt(e).toSeq.flatMap(argumentAssertions(context, e, _, e.args)), transformChildren(e))
        case e: Annotated => transformAnnotated(e)
        case _ => transformChildren(e)
      }
    }

    private def transformDeclaration(promoted: Set[Identifier], e: Expr): Expr = {
      object transformer extends ConcreteOOSelfTreeTransformer {
        override def transform(e: Expr): Expr = e match {
          case Let(vd, value, rest) if promoted(vd.id) =>
            LetVar(transform(vd.toVar), transform(value), transform(rest)).copiedFrom(e)

          case LetVar(vd, value, rest) if promoted(vd.id) && !vd.flags.contains(IsVar) =>
            LetVar(transform(vd.toVar), transform(value), transform(rest)).copiedFrom(e)

          case v: Variable if promoted(v.id) =>
            Variable(v.id, transform(v.tpe), (v.flags :+ IsVar).distinct).copiedFrom(v)

          case _ =>
            super.transform(e)
        }
      }

      transformer.transform(e)
    }

    private def refreshStatement(context: RewriteContext, tree: Expr, refresh: Refresh): Expr = {
      if (!context.declared(refresh.holder.id)) {
        throw UnmutatedParameterException(tree, refresh.holder.id.name)
      }

      if (context.isOutOfScope(refresh.condition)) {
        throw ConditionOutOfScopeException(tree)
      }

      if (context.isOutOfScope(refresh.value)) {
        throw KeyOutOfScopeException(tree)
      }

      val assignment = Assignment(refresh.holder, refresh.value).copiedFrom(tree)

      if (refresh.condition == BooleanLiteral(true)) {
        return assignment
      }

      val guard = Annotated(refresh.condition, Seq(DropVCs)).copiedFrom(tree)

      IfExpr(guard, assignment, UnitLiteral().copiedFrom(tree)).copiedFrom(tree)
    }

    private def withAssertion(context: RewriteContext, tree: Expr, condition: Expr, rest: Expr): Expr = {
      if (context.isOutOfScope(condition)) {
        throw KeyOutOfScopeException(tree)
      }

      Assert(condition, Some("distinct collection indices"), rest).copiedFrom(tree)
    }

    private def distinctAssertions(tree: Expr, indices: Iterable[(Expr, Expr)]): Seq[Expr] =
      indices.toSeq
        .distinctBy { case (first, second) => Set(first, second) }
        .map { case (first, second) => Not(Equals(first, second).copiedFrom(tree)).copiedFrom(tree) }

    private def contentPaths(heap: HeapPointApproximation, element: HeapElement): Option[Seq[HeapTargetDependency]] = try {
      Some(heap.resolvePathsTo(element))
    } catch {
      case _: HeapError => None
    }

    private def needsDistinctIndices(
      heap: HeapPointApproximation,
      paths: Map[HeapElement, Option[Seq[HeapTargetDependency]]],
      first: HeapElement,
      second: HeapElement
    )(isExposing: (HeapElement, HeapTargetDependency) => Boolean): Boolean = {
      val firstContents = heap.references(first)
      val secondContents = heap.references(second)

      // A shared location preserves aliasing even if its value is ambiguous.
      firstContents match {
        case ExactHeapReference(location: HeapLocation) if !location.isOpaque && firstContents == secondContents =>
          return false
        case _ =>
      }

      lazy val firstValue = heap.dereference(firstContents)
      lazy val secondValue = heap.dereference(secondContents)

      def holdsSameValue(condition: HeapTargetCondition): Boolean =
        firstValue.knownValue(condition).exists(secondValue.knownValue(condition).contains)

      def isExposed(element: HeapElement): Boolean =
        paths(element).forall(_.exists(dependency => isExposing(element, dependency) && !holdsSameValue(dependency.condition)))

      try {
        isExposed(first) || isExposed(second)
      } catch {
        case _: HeapError => true
      }
    }

    private def updateIndices(context: RewriteContext, heap: HeapPointApproximation, collection: Expr, index: Expr): Seq[(Expr, Expr)] = {
      val receivers = heap.resolveValues(context.analysis.resolveLocation(heap, collection)).toSeq
      val writtenElements = receivers.map(receiver => HeapElement(receiver, ElementAccessor(index)))

      def isTouchedByWrite(first: HeapElement, second: HeapElement)(element: HeapElement, dependency: HeapTargetDependency): Boolean = {
        val excluded = if (writtenElements.contains(element)) first +: second +: writtenElements else Seq(first, second)
        val isWrittenPair = writtenElements.contains(first) || writtenElements.contains(second)

        !excluded.exists(dependency.isReachable) && (isWrittenPair || writtenElements.exists(dependency.isReachable))
      }

      receivers.flatMap { receiver =>
        val elements = heap.resolveElements(receiver)
        val paths = elements.map(element => element -> contentPaths(heap, element)).toMap

        elements.combinations(2).collect {
          case Seq(first, second) if needsDistinctIndices(heap, paths, first, second)(isTouchedByWrite(first, second)) =>
            first.index -> second.index
        }
      }
    }

    private def readIndices(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, collection: Expr, index: Expr): Seq[(Expr, Expr)] = {
      def isSharedThroughSlots(read: HeapElement, other: HeapElement)(element: HeapElement, dependency: HeapTargetDependency): Boolean =
        !dependency.isDirect && !dependency.isReachable(read) && !dependency.isReachable(other)

      heap.resolveValues(context.analysis.resolveLocation(heap, collection)).toSeq
        .map(receiver => HeapElement(receiver, ElementAccessor(index)))
        .filter(read => heap.isFirstReadAt(read, ExpressionID(tree)))
        .flatMap { read =>
          val others = heap.resolveElements(read.owner).filter(_ != read)
          val paths = (read +: others).map(element => element -> contentPaths(heap, element)).toMap

          others
            .filter(other => needsDistinctIndices(heap, paths, read, other)(isSharedThroughSlots(read, other)))
            .map(other => index -> other.index)
        }
    }

    private def argumentAssertions(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, args: Seq[Expr]): Seq[Expr] = {
      def firstDifference(first: Seq[HeapAccessor], second: Seq[HeapAccessor]): Option[(Expr, Expr)] =
        first
          .zip(second)
          .dropWhile { case (left, right) => left == right }
          .headOption
          .collect { case (ElementAccessor(left), ElementAccessor(right)) => left -> right }

      val mutableArgs = args.filter(arg => symbols.isMutableType(arg.getType))
      val dependencies = mutableArgs.map { arg =>
        try {
          heap.resolvePathsTo(context.analysis.resolveLocation(heap, arg))
        } catch {
          case error: HeapError => throw SharedArgumentException(tree, error.facts)
        }
      }

      val differences = for {
        i <- dependencies.indices
        j <- dependencies.indices
        if i < j
        first <- dependencies(i)
        second <- dependencies(j)
        if first.variable == second.variable
        indices <- firstDifference(first.accessors, second.accessors)
      } yield indices

      distinctAssertions(tree, differences)
    }

    private def callAssertions(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, args: Seq[Expr]): Seq[Expr] = {
      val before = context.analysis.resolveParentHeap(context.analysis.graph.points(ExpressionID(tree)))
      val replaced = heap.resolveReplacedElements(before).flatMap { element =>
        before.resolveElements(element.owner).filter(_ != element).map(other => element.index -> other.index)
      }

      argumentAssertions(context, tree, heap, args) ++ distinctAssertions(tree, replaced)
    }

    private def pathRefresh(context: RewriteContext, tree: Expr, identifier: Identifier, accessors: Seq[HeapAccessor], value: Expr, condition: Set[HeapTargetCondition]): Refresh = {
      val holder = context.resolveVariable(tree, identifier)

      Refresh(holder, HeapAccessor.updated(holder, accessors, value), HeapTargetCondition.toExpression(condition, tree))
    }

    private def elementRefreshes(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, dependencyGraph: HeapObjectDependencyGraph, targets: HeapTargetSet): Seq[Refresh] = {
      def firstHeld(dependency: HeapTargetDependency): HeapObject =
        dependency.slots.headOption.fold(dependency.target)(_.owner)

      val mutated = targets.values
      val traversed = mutated ++ dependencyGraph.dependenciesOn(targets).flatMap(_.values)
      val collections: Set[HeapValue] = (traversed -- mutated).filter(value => heap.contains(value.elements))
      val reachable = HeapTargetSet.from(collections.flatMap(heap.resolveObjectGraph(_).targets.targets))
      val bound = reachable.filter(target => !traversed(target.value))

      bound.targets.toSeq.flatMap { target =>
        val dependencies = heap.resolveDependencyGraph(heap.resolveObjectGraph(target.value)).dependenciesOn(HeapTargetSet(OrderedSet(target)))
          .filterNot(dependency => context.pendingResults(dependency.variable))
        val source = dependencies.find(_.values.exists(collections))
        val sourceConditions = source.toSeq
          .flatMap(sourcePath => dependencies.filter(dependency => dependency.variable == sourcePath.variable && dependency.slots == sourcePath.slots))
          .map(_.condition)
          .toOrderedSet
        val aliases = dependencies.filterNot { dependency =>
          source.exists(sourcePath => (sourcePath.variable == dependency.variable && sourcePath.slots == dependency.slots) || (sourcePath.accessors == dependency.accessors && firstHeld(sourcePath) == firstHeld(dependency)))
        }

        if (aliases.nonEmpty && source.isEmpty) {
          throw AmbiguousAliasException(tree, Seq(
            s"${aliases.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} hold ${target.value.asString}, an element of ${collections.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
            "no path through that collection reaches it"
          ))
        }

        aliases.foreach(dependencyGraph.ensureNotAmbiguous)

        val conditionsByPath = aliases.orderedGroupMapReduce(dependency => (dependency.variable, dependency.accessors))(dependency => HeapTargetCondition.and(OrderedSet(dependency.condition), sourceConditions))(_ ++ _)

        conditionsByPath.toSeq.map { case ((identifier, accessors), conditions) =>
          val value = HeapAccessor.toExpression(context.resolveVariable(tree, source.get.variable), source.get.accessors)

          pathRefresh(context, tree, identifier, accessors, value, conditions)
        }
      }
    }

    private def aliasRefreshes(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, dependencyGraph: HeapObjectDependencyGraph, receiver: Expr, ownPath: VariablePath, sharing: Seq[HeapTargetDependency], targets: HeapTargetSet, excluded: Set[Identifier]): Seq[Refresh] = {
      def isCyclic(accessors: Seq[HeapAccessor]): Boolean = targets.targets.exists { target =>
        accessors.exists(_.isInstanceOf[ElementAccessor]) || heap.resolveObjectGraph(target.value).resolvePath(accessors).values.contains(target.value)
      }

      def isInfeasible(dependency: HeapTargetDependency): Boolean = {
        val (shorter, longer) = if (dependency.accessors.size < ownPath.accessors.size) (dependency.accessors, ownPath.accessors) else (ownPath.accessors, dependency.accessors)

        dependency.variable == ownPath.root.id && shorter.size < longer.size && longer.startsWith(shorter) && !isCyclic(longer.drop(shorter.size))
      }

      def isShared(dependency: HeapTargetDependency): Boolean = sharing.exists { shared =>
        shared.variable == dependency.variable && shared.accessors == dependency.accessors && dependency.condition.implies(shared.condition)
      }

      val aliases = dependencyGraph.dependenciesOn(targets)
        .filterNot(ownPath.isPathOf)
        .filterNot(dependency => excluded(dependency.variable))
        .filterNot(isInfeasible)
        .filterNot(isShared)

      if (aliases.nonEmpty && !targets.isDisjoint) {
        throw AmbiguousAliasException(tree, Seq(
          s"`${receiver.asShortString(40)}` may denote ${targets.values.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
          s"${aliases.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} may hold the one mutated"
        ))
      }

      aliases.foreach(dependencyGraph.ensureNotAmbiguous)

      val conditionsByPath = aliases.orderedGroupMapReduce(dependency => (dependency.variable, dependency.accessors))(dependency => OrderedSet(dependency.condition))(_ ++ _)

      conditionsByPath.toSeq.map { case ((identifier, accessors), conditions) =>
        pathRefresh(context, tree, identifier, accessors, receiver, conditions)
      }
    }

    private def mutationRefreshes(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, receiver: Expr, accessor: HeapAccessor, value: Expr): Seq[Refresh] = try {
      val location = context.analysis.resolveLocation(heap, receiver)
      val targets = heap.dereference(heap.references(location)).toTargets
      val path = VariablePath.of(receiver)
      val dependencyGraph = heap.resolveDependencyGraph(heap.resolveObjectGraph(location))
      val dependencies = dependencyGraph.dependencies
      val ownLocations = dependencies.filter(dependency => dependency.target.isLocation && path.isPathOf(dependency))
      val sharing = for {
        dependency <- dependencies.toSeq
        if dependency.target.isLocation && dependency.variable != path.root.id
        own <- ownLocations
        if own.target == dependency.target && !own.condition.isDisjoint(dependency.condition)
      } yield dependency.copy(condition = dependency.condition.and(own.condition))
      val ownRefresh = Refresh(path.root, HeapAccessor.updated(path.root, path.accessors :+ accessor, value), BooleanLiteral(true).copiedFrom(tree))
      val sharedRefreshes = sharing
        .orderedGroupMapReduce(shared => (shared.variable, shared.accessors))(shared => OrderedSet(shared.condition))(_ ++ _)
        .toSeq
        .sortBy { case ((identifier, accessors), _) => (identifier.uniqueName, accessors.toString) }
        .map { case ((identifier, accessors), conditions) => pathRefresh(context, tree, identifier, accessors, receiver, conditions) }

      ownRefresh +: (aliasRefreshes(context, tree, heap, dependencyGraph, receiver, path, sharing, targets, OrderedSet.empty) ++ sharedRefreshes ++ elementRefreshes(context, tree, heap, dependencyGraph, targets))
    } catch {
      case error: HeapError => throw AmbiguousAliasException(tree, error.facts)
    }

    private def innerRefreshes(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, before: Option[HeapPointApproximation], path: VariablePath, excluded: Set[Identifier]): Seq[Refresh] = try {
      def isUnchanged(previous: HeapPointApproximation, held: HeapObject): Boolean = {
        val reached = previous.resolveObjectGraph(held).targets.values ++ heap.resolveObjectGraph(held).targets.values

        reached.forall { target =>
          val slots = previous.resolveSlots(target) ++ heap.resolveSlots(target)
          val holders = if (previous.contains(target)) slots :+ target else slots

          holders.forall(holder => previous.references.get(holder) == heap.references.get(holder))
        }
      }

      val holderHeap = before.getOrElse(heap)
      val graph = holderHeap.resolveObjectGraph(HeapVariable(path.root.id))
      val dependencyGraph = holderHeap.resolveDependencyGraph(graph)
      val roots = graph.resolvePath(path.accessors)
      val inner = roots.flatMap(holderHeap.resolveObjectGraph(_).targets).filter(reached => !roots.values(reached.value))
      val rootDependencies = dependencyGraph.dependenciesOn(roots)
      val holders = dependencyGraph.dependenciesOn(inner)
        .filterNot(path.isPrefixOf)
        .filterNot(dependency => excluded(dependency.variable))
        .filterNot(dependency => rootDependencies.exists(_.isPrefixOf(dependency)))

      if (holders.isEmpty) {
        return Seq.empty
      }

      val argument = HeapAccessor.asString(path.root.id, path.accessors)
      val previous = before.getOrElse(throw InnerAliasException(tree, Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} also reach objects inside $argument")))

      holders.foreach(dependencyGraph.ensureNotAmbiguous)

      val conditionsByHolder = holders.orderedGroupMapReduce(holder => (holder.variable, holder.accessors, holder.target))(holder => OrderedSet(holder.condition))(_ ++ _)

      conditionsByHolder.toSeq.flatMap { case ((variable, accessors, held), conditions) =>
        val holderPath = HeapAccessor.asString(variable, accessors)
        val sources = heap.resolveDependencyGraph(heap.resolveObjectGraph(held)).dependencies

        sources.find(source => source.target == held && path.isPrefixOf(source)) match {
          case Some(source) =>
            Seq(pathRefresh(context, tree, variable, accessors, HeapAccessor.toExpression(path.root, source.accessors), conditions))

          case None if isUnchanged(previous, held) =>
            Seq.empty

          case None =>
            throw InnerAliasException(tree, Seq(
              s"$holderPath holds ${held.asString}, which is inside $argument",
              "the call may replace it there"
            ))
        }
      }
    } catch {
      case error: HeapError => throw InnerAliasException(tree, error.facts)
    }

    private def pathRefreshes(context: RewriteContext, tree: Expr, heap: HeapPointApproximation, before: Option[HeapPointApproximation], path: VariablePath, excluded: Set[Identifier]): Seq[Refresh] = try {
      val graph = heap.resolveObjectGraph(HeapVariable(path.root.id))
      val targets = graph.resolvePath(path.accessors)
      val receiver = HeapAccessor.toExpression(path.root, path.accessors)
      val dependencyGraph = heap.resolveDependencyGraph(graph)

      (aliasRefreshes(context, tree, heap, dependencyGraph, receiver, path, Seq.empty, targets, excluded) ++ elementRefreshes(context, tree, heap, dependencyGraph, targets)).filterNot(refresh => excluded(refresh.holder.id)) ++
        innerRefreshes(context, tree, heap, before, path, excluded)
    } catch {
      case error: HeapError => throw AmbiguousAliasException(tree, error.facts)
    }

    private def resolveCallHeap(context: RewriteContext, call: ProgramPoint): Option[HeapPointApproximation] =
      Option.when(context.analysis.isEntered(call.e))(context.analysis.resolveParentHeap(call))

    private def writeBackRefreshes(context: RewriteContext, tree: Assignment, heap: HeapPointApproximation, target: Expr): Seq[Refresh] = {
      val valueVariables = exprOps.variablesOf(tree.value).map(_.id)
      val before = valueVariables.flatMap(context.resultCalls.get).headOption.flatMap(resolveCallHeap(context, _))
      val ownRefresh = Refresh(tree.v, tree.value, BooleanLiteral(true).copiedFrom(tree))

      ownRefresh +: pathRefreshes(context, tree, heap, before, VariablePath.of(target), valueVariables)
    }

    private def captureRefreshes(context: RewriteContext, tree: ApplyLetRec, heap: HeapPointApproximation): Seq[Refresh] = {
      val captures = context.analysis.resolveLocalFunction(tree.id).toSeq
        .flatMap(_.capturedVariables)
        .filter(vd => capturedMutations(tree.id)(vd.id))

      val before = resolveCallHeap(context, context.analysis.graph.points(ExpressionID(tree)))

      captures.flatMap(vd => pathRefreshes(context, tree, heap, before, VariablePath(vd.toVariable, Seq.empty), OrderedSet.empty))
    }
  }

  private def rewrite(body: Expr, analysis: => HeapApproximationAnalysis)(using Symbols): Expr = try {
    AssignmentRewriter(body, analysis).rewrite()
  } catch {
    case error: DanglingIndex =>
      val bindings = exprOps.collect[String] {
        case Let(vd, value, _) if error.variables.contains(vd.id) => OrderedSet(s"`${vd.id.name}` is bound to `${value.asShortString(40)}`")
        case _ => OrderedSet.empty
      }(body)

      throw DanglingIndexException(error.element.index, error.facts ++ bindings.toSeq.sorted)
  }

  /** `body`, the body of `fd`, rewritten from the heap approximation of `fd`. */
  def rewriteBody(fd: FunDef, body: Expr)(using Symbols): Expr =
    rewrite(body, HeapApproximationAnalysis.refineDefinition(fd.typed))

  /** The body of the specification `lambda`, rewritten from the heap approximation of `lambda`. */
  def rewriteSpecificationBody(lambda: Lambda)(using Symbols): Expr =
    rewrite(lambda.body, HeapApproximationAnalysis.refineSpecification(lambda))
}

/** Rewrites the mutations of aliased objects into assignments that refresh every variable holding them, from a heap approximation of each function. */
class AssignmentRewrite(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
  extends oo.SimplePhase
     with IdentitySorts
     with oo.SimplyCachedClasses
     with oo.SimplyCachedTypeDefs
     with AssignmentRewrites { self =>
  import s._

  override protected final val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)]((fd, context) =>
    getDependencyKey(fd.id)(using context.symbols)
  )

  /** Rewrites the functions of `symbols`, normalized first. */
  protected class TransformerContext(override val s: self.s.type, override val t: s.type)
                                    (using val symbols: s.Symbols)
    extends oo.ConcreteTreeTransformer(s, t) {

    /** The symbols with every function normalized. */
    lazy val preprocessed: s.Symbols = symbols.withFunctions(symbols.functions.values.toSeq.map(preprocessFunction))

    override def transform(fd: s.FunDef): t.FunDef = {
      given s.Symbols = preprocessed

      def rewriteSpecification(spec: exprOps.Specification): exprOps.Specification = spec match {
        case exprOps.Postcondition(lambda @ Lambda(params, post)) if exprOps.containsEffect(post) =>
          exprOps.Postcondition(Lambda(params, rewriteSpecificationBody(lambda)).copiedFrom(lambda))

        case exprOps.Precondition(pre) if exprOps.containsEffect(pre) =>
          exprOps.Precondition(rewriteSpecificationBody(Lambda(Seq.empty, pre).copiedFrom(pre)))

        case _ =>
          spec
      }

      val preprocessedFd = preprocessed.getFunction(fd.id)
      val (specs, bodyOpt) = exprOps.deconstructSpecs(preprocessedFd.fullBody)

      if (bodyOpt.isEmpty) {
        return super.transform(fd)
      }

      val body = bodyOpt.get
      val transformedBody = rewriteBody(preprocessedFd, body)
      val transformedSpecs = specs.map(rewriteSpecification)
      val transformedFullBody = exprOps.reconstructSpecs(transformedSpecs, Some(transformedBody), fd.returnType)

      super.transform(fd.copy(fullBody = transformedFullBody).copiedFrom(fd))
    }

    /** `fd` with its body and specifications preprocessed: every expression a fresh instance. */
    private def preprocessFunction(fd: FunDef): FunDef = {
      def preprocessExpression(e: Expr): Expr = exprOps.postMap {
        case v: Variable => Some(Variable(v.id, v.tpe, v.flags).copiedFrom(v))
        case e =>
          val exprOps.Deconstructor(children, builder) = e: @unchecked

          Some(builder(children).copiedFrom(e))
      }(e)

      val (specs, bodyOpt) = exprOps.deconstructSpecs(fd.fullBody)
      val preprocessedBody = bodyOpt.map(preprocessExpression)
      val preprocessedSpecs = specs.map(_.transform(preprocessExpression))

      fd.copy(fullBody = exprOps.reconstructSpecs(preprocessedSpecs, preprocessedBody, fd.returnType)).copiedFrom(fd)
    }
  }

  override protected def getContext(syms: s.Symbols) = new TransformerContext(self.s, self.t)(using syms)
}

object AssignmentRewrite {
  /** The phase over the trees `tt`. */
  def apply(tt: Trees)(using inox.Context): ExtractionPipeline {
    val s: tt.type
    val t: tt.type
  } = {
    class Impl(override val s: tt.type, override val t: tt.type) extends AssignmentRewrite(s)(t)

    new Impl(tt, tt)
  }
}
