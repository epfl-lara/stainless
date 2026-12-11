/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec

/** A recursive function or lambda that returns an object reachable from its parameters. */
class OpaqueEffectException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this recursive function or lambda returns an object reachable from its parameters -- " +
    "AssignmentRewrite treats its calls as opaque and cannot import such an effect")

/** A recursive function or lambda whose result or mutated parameters share a mutable object. */
class NonFreshResultException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this recursive function or lambda returns a result, or leaves a mutated parameter, in which a mutable object is shared -- " +
    "AssignmentRewrite treats its calls as opaque and assumes they leave disjoint trees")

/** A call whose effect cannot be expressed at the call site. */
class UnimportableCallException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "the effect of this call cannot be expressed at the call site")

/** A mutation or copy of an object that a loop no longer tells apart. */
class LoopSummaryException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "this mutates or copies an object that a loop created in an earlier iteration, which the analysis no longer tells apart from the objects of other iterations")

/** A collection used together with its copy. */
class SharedCollectionException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "a collection and its copy are both used after the copy -- they share their mutable elements")

/** A mutable `Array.fill` default that is not fresh. */
class NonFreshDefaultException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  "the default value of `Array.fill` must be fresh -- every position would hold the same object")

/** A call whose arguments reach a common object, for the reasons `facts` gives. */
class SharedArgumentException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "an object is reachable through two different paths of this call's arguments -- the callee assumes they are distinct", facts)

/** A call that replaces an element of a collection whose other elements are known at the call, at a position the call site cannot name. */
class ReplacedElementException(tree: inox.ast.Trees#Tree, facts: Seq[String]) extends AliasingRewriteException(tree,
  "this call replaces an element of a collection whose other elements are known here, at a position the call cannot compare with theirs", facts)

trait HeapApproximationAnalyses extends HeapApproximationGraphs {
  import s._

  /** A parameter the function mutates, and the local variable `FunctionRewrite` copied it into. */
  case class MutatedParameter(param: Identifier, copy: Identifier)

  /** A function whose body the analysis can enter: a top-level function, a local function or a lambda. */
  sealed abstract class FunctionDefinition(using symbols: Symbols) {
    /** The free variables of the body that are not parameters, in a stable order. */
    lazy val capturedVariables: Seq[ValDef] = sorted(exprOps.variablesOf(body) -- params.map(_.toVariable))

    /** The control-flow graph of the body, over the parameters and the captured variables. */
    lazy val graph: HeapApproximationGraph = HeapApproximationGraph.build(params, capturedVariables, body)

    /** The parameters the function mutates, found from the copies that `FunctionRewrite` adds. */
    lazy val mutatedParameters: Set[MutatedParameter] = exprOps.collect[MutatedParameter] {
      case ParameterCopy(copy, parameter) if (params ++ capturedVariables).exists(param => param.id == parameter.id && symbols.isMutableType(param.tpe)) =>
        OrderedSet(MutatedParameter(parameter.id, copy.id))
      case _ =>
        OrderedSet.empty
    }(body)

    /** The parameters of the function. */
    def params: Seq[ValDef]

    /** The body of the function, without its specifications. */
    def body: Expr

    /** Whether a call to this function can reach it again. */
    def isRecursive: Boolean

    /** Whether calls to this function are summarized rather than entered. */
    def isOpaque: Boolean = isRecursive

    /** `variables` as declarations, in a stable order. */
    protected def sorted(variables: Set[Variable]): Seq[ValDef] =
      variables.toSeq.map(_.toVal).sortBy(_.id.uniqueName)
  }

  /** A top-level function. */
  case class GlobalFunctionDefinition(tfd: TypedFunDef)(using symbols: Symbols) extends FunctionDefinition {
    /** Whether the function has a body, rather than being abstract or external. */
    lazy val hasBody: Boolean = exprOps.deconstructSpecs(tfd.fullBody)._2.isDefined

    lazy val isRecursive: Boolean = symbols.isRecursive(tfd.id)

    def params: Seq[ValDef] = tfd.params
    def body: Expr = exprOps.deconstructSpecs(tfd.fullBody)._2.get
  }

  /** A function defined by a `LetRec`, with the local functions visible where it is defined. */
  case class LocalFunctionDefinition(fd: LocalFunDef, visible: Map[Identifier, LocalFunDef])(using Symbols) extends FunctionDefinition {
    /** The visible local functions that a call to this one can reach. */
    lazy val reachableCalls: Set[Identifier] = {
      @tailrec
      def reach(pending: List[Identifier], visited: Set[Identifier]): Set[Identifier] = pending match {
        case Nil => visited
        case identifier :: rest if visited(identifier) || !visible.contains(identifier) => reach(rest, visited)
        case identifier :: rest => reach(rest ++ exprOps.innerFunctionCalls(LocalFunctionDefinition.bodyOf(visible(identifier))), visited + identifier)
      }

      reach(exprOps.innerFunctionCalls(body).toList, OrderedSet.empty)
    }

    lazy val isRecursive: Boolean = reachableCalls(fd.id)

    /** The free variables of this function and of the local functions it reaches, which are all in scope where it is defined. */
    override lazy val capturedVariables: Seq[ValDef] = {
      def freeVariables(local: LocalFunDef): Set[Variable] =
        exprOps.variablesOf(LocalFunctionDefinition.bodyOf(local)) -- local.params.map(_.toVariable)

      sorted(freeVariables(fd) ++ (reachableCalls - fd.id).flatMap(id => freeVariables(visible(id))))
    }

    def params: Seq[ValDef] = fd.params
    def body: Expr = LocalFunctionDefinition.bodyOf(fd)
  }

  object LocalFunctionDefinition {
    /** The body of `local`, without its specifications. */
    def bodyOf(local: LocalFunDef): Expr = exprOps.deconstructSpecs(local.fullBody)._2.get
  }

  /** A lambda, always summarized. */
  case class LambdaFunctionDefinition(lambda: Lambda)(using Symbols) extends FunctionDefinition {
    val isRecursive: Boolean = false

    override val isOpaque: Boolean = true

    def params: Seq[ValDef] = lambda.params
    def body: Expr = lambda.body
  }

  /** The analysis of a local function or lambda body, kept to check it and to rewrite it later. */
  sealed abstract class FunctionAnalysis(using symbols: Symbols) {
    val definition: FunctionDefinition
    val analysis: HeapApproximationAnalysis

    /** The graph of the analyzed body. */
    private def graph: HeapApproximationGraph = definition.graph

    /** The captured mutable variables whose objects the body mutates, directly or by calling a local function that captures them. */
    def resolveCapturedMutations: Set[Identifier] = capturedVariablesMutatedBy(withFields = true)

    /** The captured mutable variables whose objects the body may replace an element of: those it updates at an index or key, writes
     * back into, or lets a local function it calls mutate.
     */
    def resolveCapturedReplacements: Set[Identifier] = capturedVariablesMutatedBy(withFields = false)

    private def capturedVariablesMutatedBy(withFields: Boolean): Set[Identifier] = {
      def resolveReceiver(heap: HeapPointApproximation, receiver: Expr): HeapTargetSet =
        heap.dereference(heap.references(analysis.resolveLocation(heap, receiver))).toTargets

      def resolveCalleeCaptures(heap: HeapPointApproximation, id: Identifier): HeapTargetSet = {
        val callee = analysis.resolveLocalFunction(id).filterNot(_.isRecursive)
        val captures = callee.toSeq.flatMap(_.capturedVariables).filter(vd => symbols.isMutableType(vd.tpe))

        HeapTargetSet.from(captures.flatMap(vd => heap.resolveObjectGraph(HeapVariable(vd.id)).targets.targets))
      }

      def resolveMutated(heap: HeapPointApproximation, e: Expr): HeapTargetSet = e match {
        case FieldAssignment(receiver, _, _) if withFields => resolveReceiver(heap, receiver)
        case ArrayUpdate(receiver, _, _) => resolveReceiver(heap, receiver)
        case MutableMapUpdate(receiver, _, _) => resolveReceiver(heap, receiver)
        case assignment @ ParameterWriteBack(_) => heap.resolveObjectGraph(HeapVariable(assignment.v.id)).targets
        case ApplyLetRec(id, _, _, _, _) => resolveCalleeCaptures(heap, id)
        case _ => HeapTargetSet(OrderedSet.empty)
      }

      def isMutated(variable: HeapVariable): Boolean = graph.points.values.exists { point =>
        analysis.heapAt.get(point.id).exists { heap =>
          val mutated = resolveMutated(heap, point.e)

          val graph = heap.resolveObjectGraph(variable)

          !graph.targets.intersect(mutated).isEmpty || (!mutated.isEmpty && graph.isOpaque)
        }
      }

      definition.capturedVariables
        .filter(vd => symbols.isMutableType(vd.tpe))
        .map(vd => HeapVariable(vd.id))
        .filter(isMutated)
        .map(_.identifier)
        .toOrderedSet
    }

    /** Rejects a body that mutates an object reachable from a captured mutable variable. */
    def ensureNoCapturedMutation(): Unit = {
      if (resolveCapturedMutations.nonEmpty) {
        throw CapturedMutationException(definition.body)
      }
    }
  }

  /** The analysis of a local function. */
  case class LocalFunctionAnalysis(definition: LocalFunctionDefinition, analysis: HeapApproximationAnalysis)(using Symbols) extends FunctionAnalysis

  /** The analysis of a lambda. */
  case class LambdaFunctionAnalysis(definition: LambdaFunctionDefinition, analysis: HeapApproximationAnalysis)(using Symbols) extends FunctionAnalysis

  /** The heap at every program point of a function graph, with the functions analyzed so far. */
  case class HeapApproximationAnalysis(
    graph: HeapApproximationGraph,

    heapAt: Map[ExpressionID, HeapPointApproximation],

    definitions: Map[Identifier, FunctionDefinition] = OrderedMap.empty,
    functions: Map[ExpressionID, FunctionAnalysis] = OrderedMap.empty
  ) {
    /** The heap leaving `point`, without the results it read, empty when the point has not been reached yet. */
    def resolveHeapAt(point: ExpressionID): HeapPointApproximation =
      heapAt
        .get(point)
        .fold(HeapPointApproximation.empty(graph.pointAt(point)))(_.withoutResults(graph.dependsOn(point)))

    /** The heap flowing into `point` from its single parent, pruned to the scope of the point. */
    def resolveParentHeap(point: ProgramPoint)(using Symbols): HeapPointApproximation = {
      val parents = graph.parentsOf(point)

      if (parents.size > 1) {
        throw new IllegalStateException(s"${point.e} has several parents but is not a join point")
      }

      parents.headOption
        .fold(HeapPointApproximation.empty(point.scope))(parent => resolveHeapAt(parent.id))
        .finalize(point.scope)
    }

    /** Records `heap` at `point`, without the conditions on the variables of the graph out of scope there, and after forgetting
     * the variables of the graph that are dead there.
     *
     * The heap of the exit keeps its conditions: it is the outcome of the function, whose callers translate its variables.
     *
     * Forgetting a dead variable is only an optimization, unlike the pruning of what goes out of scope. It keeps the unmutated
     * parameters, whose trees the exit of an opaque function is checked against, the variables `point` writes, whose new value its
     * heap must still show, and those reaching a collection that a pending result reaches, or a collection that none of the kept
     * variables and pending results reaches but one of whose elements holds what they reach, as the refreshes of that element go
     * through it.
     */
    def withHeap(point: ProgramPoint, heap: HeapPointApproximation)(using Symbols): HeapApproximationAnalysis = {
      val outOfScope = if point.id == graph.exitpoint then OrderedSet.empty[Identifier] else graph.locals -- graph.variablesInScopeAt(point)
      val unused = heap.variables.collect {
        case HeapVariable(identifier) if graph.locals(identifier) && !graph.unmutatedParameters(identifier) && !graph.variablesLiveAt(point)(identifier) && !point.assignedVariables(identifier) => identifier
      }

      val pending = heap.results.values.flatMap(heap.resolveObjectGraph(_).targets.values).filter(value => heap.contains(value.elements)).toOrderedSet

      @tailrec
      def resolveDead(dead: Set[Identifier]): Set[Identifier] = {
        val held = (heap.variables.map(_.identifier) -- dead).flatMap(identifier => heap.resolveVariable(identifier).toSet) ++ heap.results.values
        val reached: Set[HeapValue] = held.flatMap(heap.resolveObjectGraph(_).targets.values)

        def holdsReached(collection: HeapValue): Boolean =
          heap.resolveElements(collection).exists(element => heap.resolveObjectGraph(element).targets.values.exists(reached))

        val needed = dead.filter { identifier =>
          heap.resolveObjectGraph(HeapVariable(identifier)).targets.values.exists(value => pending(value) || (!reached(value) && holdsReached(value)))
        }

        if (needed.isEmpty) {
          return dead
        }

        resolveDead(dead -- needed)
      }

      val dead = resolveDead(unused)
      val pruned = heap
        .withoutConditionOn(outOfScope)
        .withoutReferencesOf(dead)
        .finalize(heap.scope)

      copy(heapAt = heapAt + (point.id -> pruned))
    }

    /** The local function named `id`, if it is known. */
    def resolveLocalFunction(id: Identifier): Option[LocalFunctionDefinition] =
      definitions.get(id).collect { case definition: LocalFunctionDefinition => definition }

    /** Whether `call` is entered rather than summarized: its body is known and it is not recursive. */
    def isEntered(call: Expr)(using symbols: Symbols): Boolean = call match {
      case fi: FunctionInvocation => exprOps.deconstructSpecs(fi.tfd.fullBody)._2.isDefined && !symbols.isRecursive(fi.id)
      case ApplyLetRec(id, _, _, _, _) => resolveLocalFunction(id).exists(!_.isRecursive)
      case _ => false
    }

    /** The object `e` designates in `heap`, looking through bindings to the expression producing the value. */
    def resolveLocation(heap: HeapPointApproximation, e: Expr): HeapLocation =
      heap.results(graph.exitOf(e))

    /** The reference to the result of `e`, or none when `e` is not mutable. */
    def resolveExpression(heap: HeapPointApproximation, e: Expr)(using symbols: Symbols): HeapReference = {
      if (!symbols.isMutableType(e.getType)) {
        return NoHeapReference
      }

      ExactHeapReference(resolveLocation(heap, e))
    }

    /** Records the definition of the function `identifier`. */
    def withDefinition(identifier: Identifier, definition: FunctionDefinition): HeapApproximationAnalysis =
      copy(definitions = definitions + (identifier -> definition))

    /** Records the analysis of the function whose body is `body`. */
    private def withFunction(body: ExpressionID, function: FunctionAnalysis): HeapApproximationAnalysis =
      copy(functions = functions + (body -> function))

    /** This analysis and those of the functions nested in it. */
    def analyses: Seq[HeapApproximationAnalysis] =
      this +: functionAnalyses.map(_.analysis)

    /** The analyses of the functions nested in this one, at any depth. */
    def functionAnalyses: Seq[FunctionAnalysis] =
      functions.values.toSeq.flatMap(function => function +: function.analysis.functionAnalyses)

    /** Rejects an opaque function whose result or mutated parameters a caller could not rebuild from its summary: they must end as disjoint trees, apart from what its other parameters reach. */
    def ensureOpaque(definition: FunctionDefinition)(using Symbols): Unit = {
      def isCopy(e: Expr): Boolean = e match {
        case Variable(id, _, _) => definition.mutatedParameters.exists(_.copy == id)
        case _ => false
      }

      def resolveReturned(exit: HeapPointApproximation): Set[HeapValue] = {
        def resultsOf(e: Expr): Seq[Expr] = e match {
          case Let(_, _, rest) => resultsOf(rest)
          case LetVar(_, _, rest) => resultsOf(rest)
          case Block(_, last) => resultsOf(last)
          case other => Seq(other)
        }

        val returns = exprOps.collect[Expr] {
          case Return(e) => OrderedSet(e)
          case _ => OrderedSet.empty
        }(definition.body)

        val returnedIDs = (resultsOf(definition.body) ++ returns)
          .map(ExpressionID(_))
          .toOrderedSet

        exit
          .dereference(exit.resolveResult(graph.exitpoint))
          .flatMap {
            case tuple: HeapTuple if returnedIDs(ExpressionID(tuple.site.expr)) =>
              val Tuple(exprs) = tuple.site.expr: @unchecked
              val components = exprs.zipWithIndex.collect {
                case (component, index) if !isCopy(component) => exit.dereference(exit.references(HeapTupleField(tuple, TupleAccessor(index + 1))))
              }

              HeapReference.union(components)

            case target =>
              ExactHeapReference(target)
          }
          .toSet
          .collect { case value: HeapValue => value }
      }

      def returnsParameter(exit: HeapPointApproximation): Boolean = {
        val returned = resolveReturned(exit).flatMap(value => exit.resolveObjectGraph(value).targets.values)
        val reachable = graph.unmutatedParameters.flatMap(id => exit.resolveObjectGraph(HeapVariable(id)).targets.values)

        reachable.exists(returned)
      }

      def leavesEntangled(exit: HeapPointApproximation): Boolean =
        exit.results
          .get(graph.exitpoint)
          .map(exit.resolveObjectGraph)
          .exists(graph => graph.isShared || !graph.isTree)

      val exit = resolveHeapAt(graph.exitpoint)

      if (returnsParameter(exit)) {
        throw OpaqueEffectException(definition.body)
      }

      if (leavesEntangled(exit)) {
        throw NonFreshResultException(definition.body)
      }
    }
  }

  /** Refines the heap of each program point from its parents, one expression at a time.
   *
   * The diagrams on the refiners use this notation:
   * {{{
   *   x --> o          the variable x points to o
   *   @e               the location holding the result of e
   *   e'               e, one loop iteration back
   *   #e               the opaque location of what e created in earlier loop iterations, or of the originals first seen at e
   *   o.f, o[i]        a slot of o: a field, a tuple component or an element
   *   o*               the elements of the collection o, shared by the collections pointing to it
   *   original(o.f)    what o.f held before anything assigned it
   *   @original(o.f)   the location where o.f holds original(o.f)
   *   a | b            either a or b
   *   c ? a : b        a when c holds, b otherwise
   * }}}
   */
  object HeapApproximationAnalysis {
    /** Analyzes a top-level function. */
    def refineDefinition(tfd: TypedFunDef)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = GlobalFunctionDefinition(tfd)

      refineFunction(HeapApproximationAnalysis(definition.graph, OrderedMap.empty), definition)
    }

    /** Analyzes a specification, such as a postcondition, as a lambda over the variables it reads. */
    def refineSpecification(lambda: Lambda)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = LambdaFunctionDefinition(lambda)

      refineFunction(HeapApproximationAnalysis(definition.graph, OrderedMap.empty), definition)
    }

    /** Analyzes the body of `definition` from its parameters, knowing the functions of `enclosing`. */
    private def refineFunction(enclosing: HeapApproximationAnalysis, definition: FunctionDefinition)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = definition.graph
      val entryHeap = HeapPointApproximation.initial(graph.pointAt(graph.entrypoint), graph.parameters)
      val analysis = refineBody(enclosing.copy(graph = graph, heapAt = OrderedMap(graph.entrypoint -> entryHeap), functions = OrderedMap.empty))

      if (definition.isOpaque) {
        analysis.ensureOpaque(definition)
      }

      analysis
    }

    /** Refines the points of the graph until no heap changes.
     *
     * A point is refined after the points leading to it: a loop-free body refines each point once,
     * and a loop is stable before the points after it are refined. A loop always stabilizes, see `refineWhile`.
     */
    private def refineBody(analysis: HeapApproximationAnalysis)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val start = graph.points(graph.transitions(graph.entrypoint).head)

      HeapApproximationGraphFixpointRunner.forward(graph, Seq(start), analysis)((analysis, point) => {
        val newAnalysis = refineExpression(analysis, point)
        val changed = newAnalysis.heapAt.get(point.id) != analysis.heapAt.get(point.id)

        (newAnalysis, changed)
      })
    }

    /** Refines `point` according to the kind of its expression. */
    private def refineExpression(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      point.e match {
        case _ if point.id == analysis.graph.exitpoint => refineExit(analysis, point)

        case e: IfExpr => refineIf(analysis, point, e)
        case e: While  => refineWhile(analysis, point, e)

        case e: Let    => refineLet(analysis, point, e)
        case e: LetVar => refineLetVar(analysis, point, e)
        case e: LetRec => refineLetRec(analysis, point, e)

        case e @ ParameterWriteBack(_)    => refineWriteBack(analysis, point, e)
        case e: Assignment       => refineAssignment(analysis, point, e)
        case e: FieldAssignment  => refineFieldAssignment(analysis, point, e)
        case e: ArrayUpdate      => refineArrayUpdate(analysis, point, e)
        case e: MutableMapUpdate => refineMutableMapUpdate(analysis, point, e)

        case e: Block  => refineBlock(analysis, point, e)
        case e: Lambda => refineLambda(analysis, point, e)

        case _: And | _: Or | _: Not | _: Implies => refineUntracked(analysis, point)

        case e: FunctionInvocation => refineInvocation(analysis, point, e)
        case e: ApplyLetRec        => refineApplyLetRec(analysis, point, e)
        case e: Application        => refineApplication(analysis, point, e)
        case e: ArraySelect        => refineArraySelect(analysis, point, e)
        case e: MutableMapApply    => refineMutableMapApply(analysis, point, e)

        case e if isImmutableCollection(e.getType) => refineUntracked(analysis, point)
        case e if !symbols.isMutableType(e.getType) => refineUntracked(analysis, point)

        case e: FreshCopy => refineExternal(analysis, point)
        case e: Snapshot  => refineExternal(analysis, point)

        case e: Variable      => refineVariable(analysis, point, e)
        case e: ClassSelector => refineClassSelector(analysis, point, e)
        case e: TupleSelect   => refineTupleSelect(analysis, point, e)

        case e: ClassConstructor => refineClassConstructor(analysis, point, e)
        case e: Tuple            => refineTuple(analysis, point, e)

        case e: FiniteArray  => refineFiniteArray(analysis, point, e)
        case e: LargeArray   => refineLargeArray(analysis, point, e)
        case e: ArrayUpdated => refineArrayUpdated(analysis, point, e)

        case e: MutableMapWithDefault => refineMutableMapWithDefault(analysis, point, e)
        case e: MutableMapUpdated     => refineMutableMapUpdated(analysis, point, e)
        case e: MutableMapDuplicate   => refineMutableMapDuplicate(analysis, point, e)

        case e: Annotated    => refineAnnotated(analysis, point, e)
        case e: AsInstanceOf => refineAsInstanceOf(analysis, point, e)
        case e: Assert       => refineAssert(analysis, point, e)
        case e: Assume       => refineAssume(analysis, point, e)
        case e: Decreases    => refineDecreases(analysis, point, e)
        case e: Old          => refineOld(analysis, point, e)

        case e: Error  => refineError(analysis, point, e)
        case e: Choose => refineChoose(analysis, point, e)

        case e => throw UnsupportedConstructException(e)
      }
    }

    /** Whether values of `tpe` are sets or bags, which never hold mutable objects. */
    private def isImmutableCollection(tpe: Type)(using symbols: Symbols): Boolean = tpe.getType match {
      case _: SetType | _: BagType => true
      case _ => false
    }

    /** What storing `value` into a slot puts there: the location of its object, shared with the other holders of that object, or the location of the immutable value written at this site. */
    private def resolveContent(analysis: HeapApproximationAnalysis, heap: HeapPointApproximation, value: Expr)(using symbols: Symbols): (HeapReference, HeapPointApproximation) = {
      if (symbols.isMutableType(value.getType)) {
        return (analysis.resolveExpression(heap, value), heap)
      }

      val (location, registered) = heap.withImmutableLocation(ExpressionID(value))

      (ExactHeapReference(location), registered)
    }

    /** Passes the parent heap through: nothing is created.
     *
     * {{{
     *   H  ==>  H
     * }}}
     */
    private def refineUntracked(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap)
    }

    /** Joins the returning points and records what the function returns, keeping the conditions on the locals: a call drops them when it imports the result.
     *
     * {{{
     *   return a   ...   b      @exit --> o_a | o_b
     * }}}
     */
    private def refineExit(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val parents = graph.parentsOf(point).toSeq

      val parentHeaps = parents.flatMap(parent => analysis.heapAt.get(parent.id))
      val mergedHeap = HeapPointApproximation.merge(point.e, point.scope, parentHeaps)

      val returned = parents.map { parent =>
        val result = parent.e match {
          case Return(inner) => inner
          case e => e
        }

        mergedHeap.resolveResult(graph.exitOf(result))
      }

      val resultHeap = mergedHeap
        .withoutResults(graph.points.keySet)
        .withExpressionResult(point.e, HeapReference.union(returned))

      analysis.withHeap(point, resultHeap.finalize(point.scope))
    }

    /** Joins the two branches, making what they disagree on conditional on the condition.
     *
     * {{{
     *   then:  x --> a
     *   else:  x --> b    ==>    x --> c ? a : b
     *                            @if --> c ? @then : @else
     * }}}
     */
    private def refineIf(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: IfExpr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph

      def reaches(branch: Expr): Boolean =
        graph.parentsOf(point).exists(_.id == graph.exitOf(branch))

      def branchHeap(branch: Expr): HeapPointApproximation = {
        if (!reaches(branch)) {
          return HeapPointApproximation.empty(point.scope)
        }

        analysis
          .resolveHeapAt(graph.exitOf(branch))
          .finalize(point.scope)
      }

      val IfExpr(condition, thenn, elze) = e

      val thenHeap = branchHeap(thenn)
      val elzeHeap = branchHeap(elze)

      val mergedHeap = thenHeap.mergeWithCondition(e, condition, elzeHeap)

      val branchlessHeap = mergedHeap
        .withoutResults(thenn)
        .withoutResults(elze)

      if (!symbols.isMutableType(e.getType)) {
        return analysis.withHeap(point, branchlessHeap)
      }

      val thenResult = mergedHeap.resolveResult(graph.exitOf(thenn))
      val elzeResult = mergedHeap.resolveResult(graph.exitOf(elze))
      val result = (reaches(thenn), reaches(elze)) match {
        case (true, false) => thenResult
        case (false, true) => elzeResult
        case _ => HeapReference.conditional(condition, thenResult, elzeResult)
      }

      val finalHeap = branchlessHeap.withExpressionResult(e, result)

      analysis.withHeap(point, finalHeap)
    }

    /** Joins the loop entry with the previous iterations: each object the loop created goes one iteration further back, and the
     * iterations that the same variables reach are collapsed (see `collapseIterations`).
     *
     * The head always stabilizes. It keeps what it held before, as it joins its previous heap, and collapsing only merges objects,
     * so it can only grow. It is also bounded, as collapsing leaves at most one level per set of variables of each site.
     *
     * {{{
     *   entry:     x --> a
     *   back edge: x --> @n               (n created by the body)
     *   head:      x --> a | @n'          (n' is n, one iteration back)
     *   later:     x --> a | @n' | @n''   ==>    x --> a | #n    (x reaches both: #n is opaque)
     * }}}
     */
    private def refineWhile(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: While)(using symbols: Symbols): HeapApproximationAnalysis = {
      val graph = analysis.graph
      val backEdge = graph.exitOf(e.body)

      val entryHeaps = graph
        .parentsOf(point)
        .toSeq
        .filter(_.id != backEdge)
        .map(parent => analysis.resolveHeapAt(parent.id))

      val loopEntry = HeapPointApproximation.merge(e, point.scope, entryHeaps)
      val entryHeap = HeapPointApproximation
        .merge(e, point.scope, loopEntry +: analysis.heapAt.get(point.id).toSeq)
        .finalize(point.scope)

      val backHeap = analysis.resolveHeapAt(backEdge)

      if (backHeap.isEmpty) {
        return analysis.withHeap(point, entryHeap)
      }

      val previousIteration = ExpressionRegistry(ExpressionID(e))
      val iterationHeap = backHeap.withoutResults(e)
      val shiftedHeap = iterationHeap
        .withRelocate(previousIteration, iterationHeap.created(loopEntry))
        .finalize(point.scope)

      val joinedHeap = HeapPointApproximation.merge(e, point.scope, Seq(entryHeap, shiftedHeap))
      val finalHeap = collapseIterations(joinedHeap, previousIteration).finalize(point.scope)

      analysis.withHeap(point, finalHeap)
    }

    /** Collapses the iterations of a loop that the same variables reach, until none are.
     *
     * Each object a loop repeats has a level under the opaque location of its site. An object created at a site, or the location of
     * its result, is at the number of iterations it went back, under the opaque location of the site in the loop. An original is at
     * the number of originals first seen at the same site that it is held through, under the opaque location of that site: it is not
     * moved, as a slot holds the same original in every iteration, but walking a structure reads the original of an original.
     *
     * When two levels, or a level and the existing opaque location, are reached by the same variables, that level and the deeper ones
     * are collapsed: merged into the shallowest when they are only locations (see `mergeLocations`), summarized by the opaque
     * location otherwise (see `summarize`).
     *
     * {{{
     *   x --> a | @n'' | @n'     ==>    x --> a | #n,  #n --> what @n'', @n' and their slots pointed to    (n creates a value)
     *   x --> a | @r'' | @r'     ==>    x --> a | @r',  @r' --> what @r'' and @r' pointed to              (r only reads)
     *   x --> o | @original(o.f) | @original(original(o.f).f)    ==>    x --> o | #r,  o.f --> #r    (both first seen at r)
     * }}}
     */
    @tailrec
    private def collapseIterations(heap: HeapPointApproximation, previousIteration: ExpressionRegistry): HeapPointApproximation = {
      def base(site: ExpressionID): ExpressionID = previousIteration.unrelocate(site).fold(site)(base)
      def level(site: ExpressionID): Int = previousIteration.unrelocate(site).fold(0)(level(_) + 1)

      def depth(original: HeapOriginalValue): Int = original.slot.owner match {
        case owner: HeapOriginalValue if owner.site == original.site => depth(owner) + 1
        case owner: HeapOriginalValue => depth(owner)
        case _ => 0
      }

      def reachedBy(reference: HeapReference, visited: Set[HeapObject]): Set[HeapObject] = reference.toSet.flatMap {
        case target if visited(target) => OrderedSet(target)
        case opaque: HeapOpaqueLocation => OrderedSet(opaque)
        case location: HeapLocation => reachedBy(heap.references(location), visited + location) + location
        case target => OrderedSet(target)
      }

      val reachers = heap.variables.toSeq
        .flatMap(variable => reachedBy(heap.references(variable), OrderedSet.empty).map(_ -> variable.identifier))
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

      def reachersOf(heapObjects: Iterable[HeapObject]): Set[Identifier] = heapObjects.flatMap(reachers).toOrderedSet

      def iteration(heapObject: HeapObject, site: ExpressionID): Seq[(HeapOpaqueLocation, Int, HeapObject)] =
        previousIteration.unrelocate(site).toSeq.map(_ => (HeapOpaqueLocation(previousIteration.relocate(base(site))), level(site), heapObject))

      val leveled = heap.objects.keySet.toSeq.flatMap {
        case instance: HeapInstance => iteration(instance, instance.site)
        case tuple: HeapTuple => iteration(tuple, tuple.site)
        case collection: HeapCollection => iteration(collection, collection.site)
        case location: HeapValueLocation => iteration(location, location.site)
        case original: HeapOriginalValue =>
          val opaque = HeapOpaqueLocation(original.site)

          Seq((opaque, depth(original), HeapOriginalLocation(original.slot)), (opaque, depth(original), original))

        case _ => Seq.empty
      }

      val repeated = leveled
        .orderedGroupMap(_._1)(entry => entry._2 -> entry._3)
        .toSeq
        .sortBy { case (opaque, _) => opaque.toString }
        .flatMap { case (opaque, objects) =>
          val levels = objects.orderedGroupMap(_._1)(_._2).toSeq.sortBy(_._1)
          val reached = levels.map { case (level, heapObjects) => level -> reachersOf(heapObjects) }

          def isRepeated(level: Int, held: Set[Identifier]): Boolean =
            (heap.contains(opaque) && reachersOf(Seq(opaque)) == held) || reached.exists { case (deeper, deeperHeld) => deeper > level && deeperHeld == held }

          reached.collectFirst { case (first, held) if isRepeated(first, held) => opaque -> levels.collect { case (level, heapObjects) if level >= first => heapObjects }.flatten }
        }
        .headOption

      if (repeated.isEmpty) {
        return heap
      }

      val (opaque, collapsed) = repeated.get

      if (!collapsed.exists(_.isValue) && !heap.contains(opaque)) {
        return collapseIterations(mergeLocations(heap, collapsed), previousIteration)
      }

      collapseIterations(summarize(heap, opaque, collapsed), previousIteration)
    }

    /** Merges `locations`, the levels of a site holding only locations, into the shallowest of them, the first: they hold objects that
     * existed before, and the merged location points to all they pointed to, but itself.
     */
    private def mergeLocations(heap: HeapPointApproximation, locations: Seq[HeapObject]): HeapPointApproximation = {
      val kept = locations.head
      val merged = heap.renamed(locations.map(location => location -> kept).toOrderedMap)
      val withoutItself = merged.references(kept).flatMap {
        case `kept` => NoHeapReference
        case target => ExactHeapReference(target)
      }

      merged.withReference(kept, withoutItself)
    }

    /** Summarizes `collapsed` by `opaque`, with the slots, element sets and originals of the values among them: the opaque location
     * points to all they and their slots pointed to.
     */
    private def summarize(heap: HeapPointApproximation, opaque: HeapOpaqueLocation, collapsed: Seq[HeapObject]): HeapPointApproximation = {
      @tailrec
      def originalsBelow(values: Set[HeapValue]): Set[HeapValue] = {
        val originals: Set[HeapValue] = heap.objects.keySet.collect { case original @ HeapOriginalValue(slot) if values(slot.owner) => original }

        if (originals.subsetOf(values)) {
          return values
        }

        originalsBelow(values ++ originals)
      }

      val values = originalsBelow(collapsed.collect { case value: HeapValue => value }.toOrderedSet)
      val slots = values.flatMap(heap.resolveSlots)
      val renaming: Map[HeapObject, HeapObject] =
        (collapsed ++ values ++ slots.map(HeapOriginalLocation(_)) ++ values.map(_.elements)).map(_ -> opaque).toOrderedMap

      val contents = HeapReference
        .union((collapsed.collect { case location: HeapLocation => location } ++ slots :+ opaque).map(heap.references(_)))
        .map(_.substitute(renaming))

      heap
        .withoutObject(slots)
        .renamed(renaming)
        .withLocation(opaque)
        .withReference(opaque, contents)
    }

    /** The block results in its last expression.
     *
     * {{{
     *   @{ ...; e } --> @e
     * }}}
     */
    private def refineBlock(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Block)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val cleared = heap.withoutResults(e)

      if (!symbols.isMutableType(e.getType)) {
        return analysis.withHeap(point, cleared)
      }

      val result = analysis.resolveExpression(heap, e.last)

      val refined = cleared
        .withExpressionResult(e, result)
        .withExpressionResult(e.last, result)

      analysis.withHeap(point, refined)
    }

    /** `val x = e`: see `refineDeclaration`. */
    private def refineLet(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Let)(using symbols: Symbols): HeapApproximationAnalysis =
      refineDeclaration(analysis, point, e.vd, e.value)

    /** `var x = e`: see `refineDeclaration`. */
    private def refineLetVar(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LetVar)(using symbols: Symbols): HeapApproximationAnalysis =
      refineDeclaration(analysis, point, e.vd, e.value)

    /** Declares `vd`, pointing to the result of `value`.
     *
     * {{{
     *   @e --> o    ==>    x --> o
     * }}}
     */
    private def refineDeclaration(analysis: HeapApproximationAnalysis, point: ProgramPoint, vd: ValDef, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val result = analysis.resolveExpression(heap, value)

      val refined = heap
        .withDeclareVariable(vd.id, result)
        .withoutResults(value)

      analysis.withHeap(point, refined)
    }

    /** Makes the variable point to the result of the assigned value.
     *
     * {{{
     *   x --> old    ==>    x --> o    (@e --> o)
     * }}}
     */
    private def refineAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assignment)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val result = analysis.resolveExpression(heap, e.value)

      val refined = heap
        .withAssignVariable(e.v.id, result)
        .withoutResults(e.value)

      analysis.withHeap(point, refined)
    }

    /** A write back of a copy changes nothing: the copy already shares its objects. */
    private def refineWriteBack(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assignment)(using symbols: Symbols): HeapApproximationAnalysis =
      refineUntracked(analysis, point)

    /** The variable results in what it points to.
     *
     * {{{
     *   x --> o    ==>    @x --> o
     * }}}
     */
    private def refineVariable(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Variable)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(e, heap.resolveVariable(e.id)))
    }

    /** Analyzes the lambda body once; the lambda itself is not tracked. */
    private def refineLambda(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Lambda)(using symbols: Symbols): HeapApproximationAnalysis = {
      if (analysis.functions.contains(ExpressionID(e.body))) {
        return refineUntracked(analysis, point)
      }

      val definition = LambdaFunctionDefinition(e)
      val function = LambdaFunctionAnalysis(definition, refineFunction(analysis, definition))
      function.ensureNoCapturedMutation()

      refineUntracked(analysis.withFunction(ExpressionID(e.body), function), point)
    }

    /** Analyzes each local function body once; the definitions themselves are not tracked. */
    private def refineLetRec(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LetRec)(using symbols: Symbols): HeapApproximationAnalysis = {
      val withBodies = e.fds.filter(fd => exprOps.deconstructSpecs(fd.fullBody)._2.isDefined)
      val visible = analysis.definitions.collect { case (id, local: LocalFunctionDefinition) => id -> local.fd } ++
        withBodies.map(fd => fd.id -> fd)

      val defined = withBodies
        .filterNot(fd => analysis.definitions.contains(fd.id))
        .foldLeft(analysis)((analysis, fd) => analysis.withDefinition(fd.id, LocalFunctionDefinition(fd, visible)))

      val functionsAnalysis = e.fds
        .flatMap(fd => defined.resolveLocalFunction(fd.id))
        .filterNot(definition => defined.functions.contains(ExpressionID(definition.body)))
        .foldLeft(defined) { (analysis, definition) =>
          val function = LocalFunctionAnalysis(definition, refineFunction(analysis, definition))

          if (definition.isRecursive) {
            function.ensureNoCapturedMutation()
          }

          analysis.withFunction(ExpressionID(definition.body), function)
        }

      refineUntracked(functionsAnalysis, point)
    }

    /** A call to a top-level function: entered when its body is known and not recursive, summarized otherwise. */
    private def refineInvocation(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FunctionInvocation)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = analysis.definitions
        .get(e.id)
        .collect { case definition: GlobalFunctionDefinition if definition.tfd == e.tfd => definition }
        .getOrElse(GlobalFunctionDefinition(e.tfd))
      val defined = analysis.withDefinition(e.id, definition)

      if (!definition.hasBody || definition.mutatedParameters.nonEmpty) {
        ensureDistinctArguments(defined, point, e.args)
      }

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(defined, point)
      }

      if (!defined.isEntered(e)) {
        return refineExternal(defined, point)
      }

      refineCall(defined, point, definition)
    }

    /** A call to a local function: entered when known and not recursive, summarized otherwise. */
    private def refineApplyLetRec(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ApplyLetRec)(using symbols: Symbols): HeapApproximationAnalysis = {
      val definition = analysis.resolveLocalFunction(e.id)
      val captured = definition.toSeq
        .flatMap(_.capturedVariables)
        .filter(vd => symbols.isMutableType(vd.tpe))
        .map(vd => HeapVariable(vd.id))

      ensureDistinctArguments(analysis, point, e.args, captured)
      definition.foreach(ensureNoReplacedCapturedElement(analysis, point, _))

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(analysis, point)
      }

      definition match {
        case Some(entered) if analysis.isEntered(e) => refineCall(analysis, point, entered)
        case _ => refineExternal(analysis, point)
      }
    }

    /** A call to a lambda value: always summarized. */
    private def refineApplication(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Application)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureDistinctArguments(analysis, point, e.args)

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(analysis, point)
      }

      refineExternal(analysis, point)
    }

    /** Enters the callee with its parameters bound to the arguments, and imports its effects and result, without the conditions on its locals.
     *
     * {{{
     *   caller:  a --> o                      f(a), where def f(p) = { p.g = C(); p }
     *   callee:  p --> o,  o.g --> n
     *   after:   a --> o,  o.g --> n',  @f(a) --> o    (n' is n, relocated to the call)
     * }}}
     */
    private def refineCall(analysis: HeapApproximationAnalysis, point: ProgramPoint, definition: FunctionDefinition)(using symbols: Symbols): HeapApproximationAnalysis = {
      val e = point.e
      val Operator(args, _) = e: @unchecked

      val heap = analysis.resolveParentHeap(point)

      val capturedVariables = definition.capturedVariables.map(vd => heap.resolveVariable(vd.id))
      val arguments = args.map(analysis.resolveExpression(heap, _)) ++ capturedVariables

      if (arguments.exists(argument => heap.dereference(argument).isAmbiguous)) {
        throw UnimportableCallException(e)
      }

      val graph = definition.graph
      val scope = graph.pointAt(graph.entrypoint)
      val scopedHeap = heap.withScope(scope)

      val initialHeap = graph.parameters
        .zip(arguments)
        .foldLeft(scopedHeap) { case (heap, (vd, argument)) => heap.withReassignVariable(vd.id, argument) }
        .withRestriction(graph.parameters.map(_.id).toOrderedSet)

      val entryAnalysis = analysis.copy(graph = graph, heapAt = OrderedMap(graph.entrypoint -> initialHeap))
      val resultAnalysis = refineBody(entryAnalysis)
      val resultHeap = resultAnalysis.resolveHeapAt(graph.exitpoint) match {
        case heap if !heap.isEmpty => heap
        case _ => initialHeap
      }

      val bindings = definition.params.zip(args).toOrderedMap
      val unstable = bindings.collect { case (vd, arg) if !isStable(arg) => vd.id }.toOrderedSet
      val translatedResultHeap = resultHeap
        .withoutConditionOn(unstable ++ graph.localVariables)
        .withSubstitution(bindings)

      val context = ExpressionRegistry(ExpressionID(e))
      val relocatedResultHeap = translatedResultHeap.withRelocate(context, translatedResultHeap.created(initialHeap))

      val finalHeap = heap
        .withOverride(relocatedResultHeap)
        .withExpressionResult(e, relocatedResultHeap.resolveResult(graph.exitpoint))

      ensureComparableReplacedElements(resultAnalysis, heap, e)

      analysis
        .copy(definitions = resultAnalysis.definitions)
        .withHeap(point, finalHeap)
    }

    /** Results in a fresh value whose content is unknown.
     *
     * {{{
     *   @e --> v    (v fresh)
     * }}}
     */
    private def refineExternal(analysis: HeapApproximationAnalysis, point: ProgramPoint)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (value, registered) = heap.withValue(ExpressionID(point.e), point.e.getType)

      analysis.withHeap(point, registered.withExpressionResult(point.e, ExactHeapReference(value)))
    }

    /** `r.f`: see `refineSlotSelect`. */
    private def refineClassSelector(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ClassSelector)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotSelect(analysis, point, e.expr, FieldAccessor(e.selector))

    /** `r._i`: see `refineSlotSelect`. */
    private def refineTupleSelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: TupleSelect)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotSelect(analysis, point, e.tuple, TupleAccessor(e.index))

    /** `a(i)`: see `refineSlotSelect`. */
    private def refineArraySelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArraySelect)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.array)

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(analysis, point)
      }

      refineSlotSelect(analysis, point, e.array, ElementAccessor(e.index))
    }

    /** `m(k)`: see `refineSlotSelect`. */
    private def refineMutableMapApply(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapApply)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.map)

      if (!symbols.isMutableType(e.getType)) {
        return refineUntracked(analysis, point)
      }

      refineSlotSelect(analysis, point, e.map, ElementAccessor(e.key))
    }

    /** Reads a slot of each value the receiver may be, sharing the location the slot points to. A slot no one assigned holds its
     * original, which the first read registers, as first seen there.
     *
     * {{{
     *   @r --> o,  o.f --> l                ==>    @r.f = l    (the read shares the location of the slot)
     *   @r --> o,  o.f unassigned           ==>    @r.f = @original(o.f),  @original(o.f) --> original(o.f)    (first seen at r)
     *   @r --> o1 | o2,  o1.f unassigned    ==>    @r.f --> @original(o1.f) | ...
     * }}}
     */
    private def refineSlotSelect(analysis: HeapApproximationAnalysis, point: ProgramPoint, receiver: Expr, accessor: HeapAccessor)(using symbols: Symbols): HeapApproximationAnalysis = {
      val e = point.e
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, receiver)
      val values = heap.resolveValues(location)
      val owners = heap.dereference(ExactHeapReference(location))

      val contents = owners.flatMap {
        case owner: HeapValue => heap.references(HeapSlot(owner, accessor))
        case opaque: HeapOpaqueLocation => ExactHeapReference(opaque)
        case _ => NoHeapReference
      }
      val withSlots = values.foldLeft(heap)((heap, owner) => heap.withSlot(HeapSlot(owner, accessor)))

      analysis.withHeap(point, withSlots.withOriginal(ExpressionID(e), contents).withExpressionResult(e, contents))
    }

    /** `r.f = e`: see `refineSlotAssignment`. */
    private def refineFieldAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FieldAssignment)(using symbols: Symbols): HeapApproximationAnalysis =
      refineSlotAssignment(analysis, point, e.obj, FieldAccessor(e.selector), e.value)

    /** `a(i) = e`: see `refineSlotAssignment`. */
    private def refineArrayUpdate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArrayUpdate)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.array)

      refineSlotAssignment(analysis, point, e.array, ElementAccessor(e.index), e.value)
    }

    /** `m(k) = e`: see `refineSlotAssignment`. */
    private def refineMutableMapUpdate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapUpdate)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureUnshared(analysis, point, e.map)

      refineSlotAssignment(analysis, point, e.map, ElementAccessor(e.key), e.value)
    }

    /** Writes a slot of the receiver; when the receiver is conditional, each candidate is written only on its branch, keeping what
     * it held otherwise, its original first seen here if nothing assigned it.
     *
     * {{{
     *   @r --> o,         @e --> w    ==>    o.f --> w
     *   @r --> c ? o : p, @e --> w    ==>    o.f --> c ? w : @original(o.f),  p.f --> c ? @original(p.f) : w
     * }}}
     */
    private def refineSlotAssignment(analysis: HeapApproximationAnalysis, point: ProgramPoint, receiver: Expr, accessor: HeapAccessor, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, receiver)
      val values = heap.resolveValues(location)

      val owners = heap.dereference(ExactHeapReference(location))

      if (owners.isOpaque) {
        throw LoopSummaryException(point.e)
      }

      val (reference, stored) = resolveContent(analysis, heap, value)
      val refined = values.foldLeft(stored) { (heap, owner) =>
        val slot = HeapSlot(owner, accessor)
        val written = owners.flatMap(candidate => if (candidate == owner) reference else heap.references(slot))

        heap.withSlot(slot).withOriginal(ExpressionID(point.e), written).withReference(slot, written)
      }

      analysis.withHeap(point, refined)
    }

    /** `C(a, b)`: see `refineConstructor`. */
    private def refineClassConstructor(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ClassConstructor)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.ct.tcd.fields.map(vd => FieldAccessor(vd.id)).zip(e.args))

    /** `(a, b)`: see `refineConstructor`. */
    private def refineTuple(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Tuple)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.exprs.zipWithIndex.map((component, index) => TupleAccessor(index + 1) -> component))

    /** `Array(a, b)`: see `refineConstructor`. */
    private def refineFiniteArray(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: FiniteArray)(using symbols: Symbols): HeapApproximationAnalysis =
      refineConstructor(analysis, point, e.elems.zipWithIndex.map((element, index) => ElementAccessor(Int32Literal(index)) -> element))

    /** `Array.fill(n)(d)` with some elements given: see `refineConstructor`. */
    private def refineLargeArray(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: LargeArray)(using symbols: Symbols): HeapApproximationAnalysis = {
      ensureFreshDefault(analysis, point, e.default)

      refineConstructor(analysis, point, e.elems.toSeq.map((index, element) => ElementAccessor(Int32Literal(index)) -> element))
    }

    /** A new map with a default: see `refineExternal`. */
    private def refineMutableMapWithDefault(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapWithDefault)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Creates a fresh value whose slots point to the results of `components`.
     *
     * {{{
     *   @a --> x,  @b --> y    ==>    n.f1 --> x,  n.f2 --> y,  @C(a, b) --> n    (n fresh)
     * }}}
     */
    private def refineConstructor(analysis: HeapApproximationAnalysis, point: ProgramPoint, components: Seq[(HeapAccessor, Expr)])(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (value, registered) = heap.withValue(ExpressionID(point.e), point.e.getType)
      val initialized = components.foldLeft(registered) { case (heap, (accessor, component)) =>
        val (content, stored) = resolveContent(analysis, heap, component)
        val slot = HeapSlot(value, accessor)

        stored.withSlot(slot).withReference(slot, content)
      }

      analysis.withHeap(point, initialized.withExpressionResult(point.e, ExactHeapReference(value)))
    }

    /** `a.updated(i, e)`: see `refineCollectionUpdated`. */
    private def refineArrayUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: ArrayUpdated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineCollectionUpdated(analysis, point, e.array, e.index, e.value)

    /** `m.updated(k, e)`: see `refineCollectionUpdated`. */
    private def refineMutableMapUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapUpdated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineCollectionUpdated(analysis, point, e.map, e.key, e.value)

    /** Creates a fresh collection sharing the elements of the source, then writes one element of its own.
     *
     * {{{
     *   s --> s*,  @e' --> w    ==>    s --> s* | n*,  n --> s* | n*,  n[i] --> w,  @e --> n    (n fresh)
     * }}}
     */
    private def refineCollectionUpdated(analysis: HeapApproximationAnalysis, point: ProgramPoint, source: Expr, index: Expr, value: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val e = point.e
      val heap = analysis.resolveParentHeap(point)

      val location = analysis.resolveLocation(heap, source)

      if (heap.dereference(ExactHeapReference(location)).isOpaque) {
        throw LoopSummaryException(e)
      }

      if (CallResult.isWithin(value)) {
        return analysis.withHeap(point, heap.withExpressionResult(e, ExactHeapReference(location)))
      }

      val (collection, registered) = heap.withCollection(ExpressionID(e), e.getType)

      if (!hasMutableElements(e)) {
        return analysis.withHeap(point, registered.withExpressionResult(e, ExactHeapReference(collection)))
      }

      val sources = heap.resolveValues(location)
      val withSources = sources.foldLeft(registered)(_.withElements(_))
      val elements = sources.foldLeft(withSources.references(collection))((elements, source) => elements.union(withSources.references(source)))
      val (reference, stored) = resolveContent(analysis, withSources, value)
      val shared = (sources + collection).foldLeft(stored)((heap, shared) => heap.withReference(shared, elements))
      val updated = shared.withAssignElement(collection, index, reference)

      analysis.withHeap(point, updated.withExpressionResult(e, ExactHeapReference(collection)))
    }

    /** Creates a fresh map sharing the elements of the source.
     *
     * {{{
     *   m --> m*    ==>    m --> m* | n*,  n --> m* | n*,  @e --> n    (n fresh)
     * }}}
     */
    private def refineMutableMapDuplicate(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: MutableMapDuplicate)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      val (collection, registered) = heap.withCollection(ExpressionID(e), e.getType)

      if (!hasMutableElements(e)) {
        return analysis.withHeap(point, registered.withExpressionResult(e, ExactHeapReference(collection)))
      }

      val location = analysis.resolveLocation(heap, e.map)

      if (heap.dereference(ExactHeapReference(location)).isOpaque) {
        throw LoopSummaryException(e)
      }

      val sources = heap.resolveValues(location)
      val withSources = sources.foldLeft(registered)(_.withElements(_))
      val elements = sources.foldLeft(withSources.references(collection))((elements, source) => elements.union(withSources.references(source)))
      val shared = (sources + collection).foldLeft(withSources)((heap, shared) => heap.withReference(shared, elements))

      analysis.withHeap(point, shared.withExpressionResult(e, ExactHeapReference(collection)))
    }

    /** Whether the elements of the collection `e` are mutable. */
    private def hasMutableElements(e: Expr)(using symbols: Symbols): Boolean = e.getType.getType match {
      case ArrayType(base) => symbols.isMutableType(base)
      case MutableMapType(_, to) => symbols.isMutableType(to)
      case _ => false
    }

    /** An annotation: see `refineInner`. */
    private def refineAnnotated(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Annotated)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** A cast shares the location of its operand, which from then on only points to what can be of the cast type: as casts are
     * checked, the rest is not the object it stands for. So do the locations it points to, down to the values, as each stands for
     * that same object; an opaque location stands for several, and keeps what it points to.
     *
     * {{{
     *   @inner --> o1 | @l,  @l --> o2 | o3    ==>    @inner --> o1 | @l,  @l --> o2,  @e = @inner    (o3 cannot be of the cast type)
     *   @inner --> o1 | @l,  @l --> o3         ==>    @inner --> o1,  @e = @inner
     * }}}
     */
    private def refineAsInstanceOf(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: AsInstanceOf)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      if (!symbols.isMutableType(e.expr.getType)) {
        return refineInner(analysis, point, e.expr)
      }

      def narrow(narrowing: HeapPointApproximation, location: HeapLocation, visited: Set[HeapLocation]): HeapPointApproximation = {
        if (location.isOpaque || visited(location)) {
          return narrowing
        }

        val inner = narrowing.references(location).toSet.collect { case inner: HeapLocation => inner }
        val narrowedInner = inner.foldLeft(narrowing)((narrowing, inner) => narrow(narrowing, inner, visited + location))

        def isEmptied(inner: HeapLocation): Boolean =
          heap.dereference(ExactHeapReference(inner)).toSet.nonEmpty && narrowedInner.dereference(ExactHeapReference(inner)).toSet.isEmpty

        val narrowed = narrowedInner.references(location).flatMap {
          case value: HeapValue if !value.canBe(e.tpe) => NoHeapReference
          case inner: HeapLocation if isEmptied(inner) => NoHeapReference
          case target => ExactHeapReference(target)
        }

        narrowedInner.withReference(location, narrowed)
      }

      val narrowedHeap = narrow(heap, analysis.resolveLocation(heap, e.expr), OrderedSet.empty)

      analysis.withHeap(point, narrowedHeap.withExpressionResult(e, analysis.resolveExpression(narrowedHeap, e.expr)))
    }

    /** An assertion: see `refineInner`. */
    private def refineAssert(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assert)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** An assumption: see `refineInner`. */
    private def refineAssume(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Assume)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** A measure: see `refineInner`. */
    private def refineDecreases(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Decreases)(using symbols: Symbols): HeapApproximationAnalysis =
      refineInner(analysis, point, e.body)

    /** An `old` outside a postcondition, which a later phase rejects: see `refineExternal`. */
    private def refineOld(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Old)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Results in the result of `inner`.
     *
     * {{{
     *   @inner --> o    ==>    @e --> o
     * }}}
     */
    private def refineInner(analysis: HeapApproximationAnalysis, point: ProgramPoint, inner: Expr)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(point.e, analysis.resolveExpression(heap, inner)))
    }

    /** An error results in nothing.
     *
     * {{{
     *   @e --> (nothing)
     * }}}
     */
    private def refineError(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Error)(using symbols: Symbols): HeapApproximationAnalysis = {
      val heap = analysis.resolveParentHeap(point)

      analysis.withHeap(point, heap.withExpressionResult(e, NoHeapReference))
    }

    /** A `choose`: see `refineExternal`. */
    private def refineChoose(analysis: HeapApproximationAnalysis, point: ProgramPoint, e: Choose)(using symbols: Symbols): HeapApproximationAnalysis =
      refineExternal(analysis, point)

    /** Whether `arg` keeps its object, or its value when immutable, wherever a condition mentioning it is evaluated. */
    private def isStable(arg: Expr)(using symbols: Symbols): Boolean = arg match {
      case v: Variable => !v.flags.contains(IsVar)
      case _ => symbols.isImmutableExpression(arg)
    }

    /** Rejects a collection that other objects may also point to. */
    private def ensureUnshared(analysis: HeapApproximationAnalysis, point: ProgramPoint, collection: Expr)(using symbols: Symbols): Unit = {
      if (!symbols.isMutableType(collection.getType)) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      if (heap.resolveObjectGraph(analysis.resolveLocation(heap, collection)).isShared) {
        throw SharedCollectionException(collection)
      }
    }

    /** Rejects arguments, or captured variables, that reach a common object or that are not trees. */
    private def ensureDistinctArguments(analysis: HeapApproximationAnalysis, point: ProgramPoint, args: Seq[Expr], captured: Seq[HeapObject] = Seq.empty)(using symbols: Symbols): Unit = {
      args.foreach(ensureUnshared(analysis, point, _))

      val heap = analysis.resolveParentHeap(point)
      val mutableArgs = args.filter(arg => symbols.isMutableType(arg.getType))
      val sources = mutableArgs.map(arg => analysis.resolveLocation(heap, arg)) ++ captured
      val labels = mutableArgs.map(arg => s"`${arg.asShortString(40)}`") ++ captured.map(_.asString)

      val graphs = labels.zip(sources.map(heap.resolveObjectGraph))
      val overlapping = graphs
        .combinations(2)
        .map { case Seq((firstLabel, first), (secondLabel, second)) => (firstLabel, secondLabel, first.targets.intersect(second.targets)) }
        .collectFirst { case (firstLabel, secondLabel, common) if !common.isEmpty =>
          Seq(s"$firstLabel and $secondLabel both reach ${common.values.map(_.asString).toSeq.sorted.head}")
        }

      val entangled = graphs.collectFirst { case (label, graph) if !graph.isTree =>
        val facts = try {
          graph.ensureIsTree()
          Seq.empty
        } catch {
          case error: HeapError => error.facts
        }

        s"what $label reaches is not a tree" +: facts
      }

      overlapping.orElse(entangled).foreach(facts => throw SharedArgumentException(point.e, facts))
    }

    /** Rejects a call whose body, as `callee` entered it, replaces an element of a collection of which `before` knows other elements, at
     * an index naming one of its variables, as the caller cannot assert that it differs from theirs.
     */
    private def ensureComparableReplacedElements(callee: HeapApproximationAnalysis, before: HeapPointApproximation, call: Expr)(using symbols: Symbols): Unit = {
      val replacing = callee.graph.points.values.filter { point =>
        callee.heapAt.contains(point.id) && (point.e match {
          case _: ArrayUpdate | _: MutableMapUpdate | _: FunctionInvocation | _: ApplyLetRec => true
          case _ => false
        })
      }

      replacing.foreach { point =>
        callee.resolveHeapAt(point.id).resolveReplacedElements(callee.resolveParentHeap(point)).foreach { element =>
          val others = before.resolveElements(element.owner).filter(_ != element)
          val local = exprOps.variablesOf(element.index).map(_.id).filter(callee.graph.localVariables).toSeq

          if (others.nonEmpty && local.nonEmpty) {
            throw ReplacedElementException(call, Seq(
              s"it replaces ${element.asString}, indexed by ${local.map(id => s"`${id.name}`").sorted.mkString(" and ")} of the callee",
              s"${others.map(_.asString).sorted.mkString(" and ")} may be the same element"
            ))
          }
        }
      }
    }

    /** Rejects a call to `definition` that may replace an element of a captured collection whose elements are known at the call, as its
     * effect does not reach the heap of the caller.
     */
    private def ensureNoReplacedCapturedElement(analysis: HeapApproximationAnalysis, point: ProgramPoint, definition: LocalFunctionDefinition)(using symbols: Symbols): Unit = {
      val replacing = analysis.functions.get(ExpressionID(definition.body)).toSeq.flatMap(_.resolveCapturedReplacements)

      if (replacing.isEmpty) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      replacing.foreach { identifier =>
        heap.resolveObjectGraph(HeapVariable(identifier)).targets.values.foreach { collection =>
          val known = heap.resolveElements(collection).filter(element => symbols.isMutableType(element.tpe))

          if (known.nonEmpty) {
            throw ReplacedElementException(point.e, Seq(
              s"it may replace an element of ${collection.asString}, which `${identifier.name}` reaches",
              s"${known.map(_.asString).sorted.mkString(" and ")} may be the same element"
            ))
          }
        }
      }
    }

    /** Rejects a mutable array default that is not a fresh value. */
    private def ensureFreshDefault(analysis: HeapApproximationAnalysis, point: ProgramPoint, default: Expr)(using symbols: Symbols): Unit = {
      if (!symbols.isMutableType(default.getType)) {
        return
      }

      val heap = analysis.resolveParentHeap(point)

      if (!heap.isFresh(analysis.resolveLocation(heap, default))) {
        throw NonFreshDefaultException(default)
      }
    }
  }
}
