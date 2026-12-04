/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec
import scala.collection.immutable.SortedSet
import scala.collection.immutable.Queue

/** A construct the heap analysis does not handle. */
class UnsupportedConstructException(tree: inox.ast.Trees#Tree) extends AliasingRewriteException(tree,
  s"this construct is not yet supported by AssignmentRewrite's heap analysis: ${tree.getClass.getSimpleName}")

trait HeapApproximationGraphs extends HeapApproximationPoints {
  import s._
  import s.exprOps.Deconstructor

  /** Iterates over the points of a graph, in a given order, until no point is left to visit. */
  object HeapApproximationGraphFixpointRunner {
    /** The points left to visit, in the order of the fixpoint. */
    final class Worklist(queue: SortedSet[ProgramPoint]) {
      /** Whether no point is left to visit. */
      def isEmpty: Boolean = queue.isEmpty

      /** Schedules `elements`. */
      def enqueueAll(elements: ProgramPoint*): Worklist = Worklist(queue ++ elements)

      /** The next point to visit, and the worklist without it. */
      def dequeue(): (ProgramPoint, Worklist) = (queue.head, Worklist(queue.tail))
    }

    /** `initial` after visiting the points of `start`, then the points each visit schedules, in the given order. */
    private def execute[S](start: Iterable[ProgramPoint], initial: S)(visit: (S, ProgramPoint) => (S, Set[ProgramPoint]))(using Ordering[ProgramPoint]): S = {
      @tailrec
      def executeAll(queue: Worklist, state: S): S = {
        if (queue.isEmpty) {
          return state
        }

        val (point, rest) = queue.dequeue()
        val (newState, scheduled) = visit(state, point)
        val newQueue = rest.enqueueAll(scheduled.toSeq*)

        executeAll(newQueue, newState)
      }

      executeAll(Worklist(SortedSet.from(start)), initial)
    }

    /** `initial` after visiting the points of `start`, then, in forward order, the points after each point that `transfer` says changed. */
    def forward[S](graph: HeapApproximationGraph, start: Iterable[ProgramPoint], initial: S)(transfer: (S, ProgramPoint) => (S, Boolean)): S =
      execute(start, initial)((state, point) => {
        val (newState, changed) = transfer(state, point)
        val scheduled = if changed then graph.nextOf(point) else OrderedSet.empty

        (newState, scheduled)
      })(using ProgramPointForwardOrdering)

    /** `initial` after visiting the points of `start`, then, in backward order, the points before each point that `transfer` says changed. */
    def backward[S](graph: HeapApproximationGraph, start: Iterable[ProgramPoint], initial: S)(transfer: (S, ProgramPoint) => (S, Boolean)): S =
      execute(start, initial)((state, point) => {
        val (newState, changed) = transfer(state, point)
        val scheduled = if changed then graph.parentsOf(point) else OrderedSet.empty

        (newState, scheduled)
      })(using ProgramPointBackwardOrdering)
  }

  /** A node of the graph: its `index` in the graph, the expression `e`, and the scope it runs in.
   *
   * A point is indexed above its parents, except for the back edge of a loop. The code after a `return` or an error has no
   * parent from the entry, and is indexed among the other points.
   */
  case class ProgramPoint(index: Int, scope: Int, e: Expr) {
    /** The id of the expression of this point. */
    def id: ExpressionID = ExpressionID(e)

    /** The variables this point declares. */
    def declaredVariables: Set[Identifier] = e match {
      case Let(vd, _, _) => OrderedSet(vd.id)
      case LetVar(vd, _, _) => OrderedSet(vd.id)

      case _ => OrderedSet.empty
    }

    /** The variables this point gives a value to: those it declares, and the one it assigns. */
    def assignedVariables: Set[Identifier] = e match {
      case Assignment(v, _) => OrderedSet(v.id)

      case _ => declaredVariables
    }

    /** The variables this point reads itself: those of the parts of its expression that have no point of their own. */
    def dependsOnVariables: Set[Identifier] = {
      val variables = e match {
        case v: Variable => OrderedSet(v)
        case w @ ParameterWriteBack(_) => OrderedSet(w.v)

        case x: Lambda => exprOps.variablesOf(x)
        case LetRec(fds, _) => {
          val parameters = fds.flatMap(fd => fd.params.map(_.toVariable)).toOrderedSet
          val locals = fds.flatMap(fd => exprOps.variablesOf(fd.fullBody)).toOrderedSet

          locals -- parameters
        }

        case w: While => (w.pred.toSeq ++ w.pred2).flatMap(exprOps.variablesOf).toOrderedSet
        case m: MatchExpr => exprOps.variablesOf(m)

        case _ => OrderedSet.empty
      }

      variables.map(_.id)
    }
  }

  /** Orders the points before the points they lead to: lowest index first. */
  object ProgramPointForwardOrdering extends Ordering[ProgramPoint] {
    def compare(a: ProgramPoint, b: ProgramPoint): Int = Integer.compare(a.index, b.index)
  }

  /** Orders the points after the points they lead to: highest index first. */
  object ProgramPointBackwardOrdering extends Ordering[ProgramPoint] {
    def compare(a: ProgramPoint, b: ProgramPoint): Int = Integer.compare(b.index, a.index)
  }

  /** The control flow of a function body, from `entrypoint` to `exitpoint`, with one point per expression.
   *
   * The `parameters` include the `captured` variables, those the body reads from the function that defines it.
   */
  case class HeapApproximationGraph private (
    parameters: Seq[ValDef],
    captured: Seq[ValDef],

    entrypoint: ExpressionID,
    exitpoint: ExpressionID,
    points: Map[ExpressionID, ProgramPoint],

    parents: Map[ExpressionID, Set[ExpressionID]],
    transitions: Map[ExpressionID, Set[ExpressionID]],
  ) {
    /** The parameters and the variables the body declares. */
    lazy val locals: Set[Identifier] = parameters.map(_.id).toOrderedSet ++ localVariables

    /** The variables the body declares. */
    lazy val localVariables: Set[Identifier] = points.values.flatMap(_.declaredVariables).toOrderedSet

    /** The parameters the body never copies into a variable: those `FunctionRewrite` found unmutated. */
    lazy val unmutatedParameters: Set[Identifier] =
      parameters.map(_.id).toOrderedSet -- points.values.collect { case ProgramPoint(_, _, ParameterCopy(_, parameter)) => parameter.id }

    /** The results each point reads: those of its operands, except the one it passes on as its own. */
    lazy val dependsOn: Map[ExpressionID, Set[ExpressionID]] = points.map { case (id, point) =>
      val Deconstructor(operands, _) = point.e: @unchecked

      id -> operands.map(exitOf).filter(_ != exitOf(point.e)).toOrderedSet
    }

    /** The variables in scope after each point: the parameters, and the variables declared on the way to it whose scope it has not left. */
    private lazy val variablesInScope: Map[ExpressionID, Set[Identifier]] = {
      val declarationScopes = points.values
        .flatMap(point => point.declaredVariables.map(_ -> point.scope))
        .toOrderedMap

      HeapApproximationGraphFixpointRunner.forward(this, points.values.filter(_.id != entrypoint), OrderedMap(entrypoint -> parameters.map(_.id).toOrderedSet))((results, point) => {
        val previous = results.get(point.id)
        val variables = parentsOf(point).foldLeft(OrderedSet.empty[Identifier])((acc, x) => acc ++ results.getOrElse(x.id, OrderedSet.empty))
        
        val newVariables = (variables ++ point.declaredVariables).filter(x => declarationScopes.get(x).forall(_ <= point.scope))
        val changed = !previous.contains(newVariables)

        (results + (point.id -> newVariables), changed)
      })
    }

    /** The variables live after each point: read later, or captured by a lambda or a local function on the way to it.
     *
     * A captured variable stays live after its scope ends, where it can no longer be designated.
     */
    private lazy val variablesLive: Map[ExpressionID, Set[Identifier]] = {
      val capturedAfter = HeapApproximationGraphFixpointRunner.forward(this, points.values.filter(_.id != entrypoint), OrderedMap(entrypoint -> captured.map(_.id).toOrderedSet))((results, point) => {
        val previous = results.get(point.id)
        val variables = parentsOf(point).foldLeft(OrderedSet.empty[Identifier])((acc, x) => acc ++ results.getOrElse(x.id, OrderedSet.empty))
        
        val newVariables = point.e match {
          case _: Lambda | _: LetRec => variables ++ point.dependsOnVariables
          case _ => variables
        }

        val changed = !previous.contains(newVariables)
        (results + (point.id -> newVariables), changed)
      })

      val liveBefore = HeapApproximationGraphFixpointRunner.backward(this, points.values, OrderedMap.empty[ExpressionID, Set[Identifier]])((results, point) => {
        val previous = results.get(point.id)
        val variables = nextOf(point).foldLeft(OrderedSet.empty[Identifier])((acc, x) => acc ++ results.getOrElse(x.id, OrderedSet.empty))
        
        val newVariables = variables -- point.assignedVariables ++ point.dependsOnVariables
        val changed = !previous.contains(newVariables)

        (results + (point.id -> newVariables), changed)
      })

      points.map { case (id, point) =>
        val read = nextOf(point).foldLeft(OrderedSet.empty[Identifier])((acc, x) => acc ++ liveBefore.getOrElse(x.id, OrderedSet.empty))

        id -> (read ++ capturedAfter.getOrElse(id, OrderedSet.empty))
      }
    }

    /** Adds the point of `e`, at `scope`, indexed after the points already added. */
    private def withProgramPoint(scope: Int, e: Expr): HeapApproximationGraph = {
      assert(!points.contains(ExpressionID(e)), s"Expression instance appears twice in the graph: $e")

      copy(points = points + (ExpressionID(e) -> ProgramPoint(points.size, scope, e)))
    }

    /** Adds an edge from `from` to `to`. */
    private def withTransition(from: ExpressionID, to: ExpressionID): HeapApproximationGraph =
      withTransitions(from, OrderedSet(to))

    /** Adds an edge from `from` to each point of `to`. */
    private def withTransitions(from: ExpressionID, to: Set[ExpressionID]): HeapApproximationGraph =
      copy(
        parents = to.foldLeft(parents)((parents, to) => parents + (to -> (parents.getOrElse(to, OrderedSet.empty) + from))),
        transitions = transitions + (from -> (transitions.getOrElse(from, OrderedSet.empty) ++ to))
      )

    /** The scope of `point`. */
    def pointAt(point: ExpressionID): Int = points(point).scope

    /** The points with an edge to `point`. */
    def parentsOf(point: ProgramPoint): Set[ProgramPoint] =
      parents.getOrElse(point.id, OrderedSet.empty).map(points)

    /** The points `point` has an edge to. */
    def nextOf(point: ProgramPoint): Set[ProgramPoint] =
      transitions.getOrElse(point.id, OrderedSet.empty).map(points)

    /** The point whose result is the result of `e`: the body of a binding, the condition of a loop, `e` itself otherwise. */
    def exitOf(e: Expr): ExpressionID = e match {
      case Let(_, _, body) => exitOf(body)
      case LetVar(_, _, body) => exitOf(body)
      case LetRec(_, body) => exitOf(body)
      case While(cond, _, _, _, _) => exitOf(cond)

      case _ => ExpressionID(e)
    }

    /** Indexes each point after its parents, ignoring the back edges of loops. */
    private def computeOrdering: HeapApproximationGraph = {
      def isBackEdge(from: ExpressionID, to: ExpressionID): Boolean = points(to).e match {
        case w: While => exitOf(w.body) == from
        case _ => false
      }

      def forwardParents(id: ExpressionID): Set[ExpressionID] =
        parents.getOrElse(id, OrderedSet.empty).filterNot(isBackEdge(_, id))

      @tailrec
      def visit(queue: Queue[ExpressionID], seen: Set[ExpressionID], ordered: Seq[ExpressionID]): Seq[ExpressionID] = {
        if (queue.isEmpty) {
          return ordered
        }

        val (id, rest) = queue.dequeue
        val newSeen = seen + id
        val ready = transitions
          .getOrElse(id, OrderedSet.empty)
          .filter(successor => !newSeen(successor) && forwardParents(successor).forall(newSeen))

        visit(rest.enqueueAll(ready), newSeen, ordered :+ id)
      }

      val roots = points.keys.filter(forwardParents(_).isEmpty)
      val ordered = visit(Queue.from(roots), OrderedSet.empty, Seq.empty)

      copy(points = ordered.zipWithIndex.map { case (id, index) => id -> points(id).copy(index = index) }.toOrderedMap)
    }

    /** The variables in scope after `point`. */
    def variablesInScopeAt(point: ProgramPoint): Set[Identifier] = variablesInScope.getOrElse(point.id, OrderedSet.empty)

    /** The variables live after `point`: read later, or captured by a lambda or a local function. */
    def variablesLiveAt(point: ProgramPoint): Set[Identifier] = variablesLive.getOrElse(point.id, OrderedSet.empty)
  }

  object HeapApproximationGraph {
    /** The graph of `e`, a body with parameters `params` that reads the variables `captured` of the function defining it, whose
     * points start at scope `baseScope`.
     */
    def build(params: Seq[ValDef], captured: Seq[ValDef], e: Expr, baseScope: Int = 0)(using symbols: Symbols): HeapApproximationGraph = {
      def isSingleton(e: Expr): Boolean = e.getClass.getName.endsWith("$")

      def buildRec(graph: HeapApproximationGraph, scope: Int, next: Set[ExpressionID], e: Expr): (ExpressionID, HeapApproximationGraph) = e match {
        // value -> let -> body -> next
        case e @ Let(_, value, body) =>
          val newPoint = ExpressionID(e)
          val (bodyPoint, graph1) = buildRec(graph, scope + 1, next, body)

          val graph2 = graph1
            .withProgramPoint(scope + 1, e)
            .withTransition(newPoint, bodyPoint)

          buildRec(graph2, scope + 1, OrderedSet(newPoint), value)

        // value -> letvar -> body -> next
        case e @ LetVar(_, value, body) =>
          val newPoint = ExpressionID(e)
          val (bodyPoint, graph1) = buildRec(graph, scope + 1, next, body)

          val graph2 = graph1
            .withProgramPoint(scope + 1, e)
            .withTransition(newPoint, bodyPoint)

          buildRec(graph2, scope + 1, OrderedSet(newPoint), value)

        // letrec -> body -> next    (the local functions get no point here)
        case e @ LetRec(_, body) =>
          val newPoint = ExpressionID(e)
          val (bodyPoint, graph1) = buildRec(graph, scope, next, body)

          val graph2 = graph1
            .withProgramPoint(scope, e)
            .withTransition(newPoint, bodyPoint)

          (newPoint, graph2)

        // value -> assignment -> next
        case e @ Assignment(_, value) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)

          buildRec(graph1, scope, OrderedSet(newPoint), value)

        // obj -> value -> obj.f = value -> next
        case e @ FieldAssignment(obj, _, value) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)
          val (valuePoint, graph2) = buildRec(graph1, scope, OrderedSet(newPoint), value)

          buildRec(graph2, scope, OrderedSet(valuePoint), obj)

        // array -> index -> value -> array(index) = value -> next
        case e @ ArrayUpdate(array, index, value) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)
          val (valuePoint, graph2) = buildRec(graph1, scope, OrderedSet(newPoint), value)
          val (indexPoint, graph3) = buildRec(graph2, scope, OrderedSet(valuePoint), index)

          buildRec(graph3, scope, OrderedSet(indexPoint), array)

        // map -> key -> value -> map(key) = value -> next
        case e @ MutableMapUpdate(map, key, value) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)
          val (valuePoint, graph2) = buildRec(graph1, scope, OrderedSet(newPoint), value)
          val (keyPoint, graph3) = buildRec(graph2, scope, OrderedSet(valuePoint), key)

          buildRec(graph3, scope, OrderedSet(keyPoint), map)

        // cond -> thn | els -> if -> next    (the if joins both branches; the condition and the branches are one scope deeper)
        case e @ IfExpr(cond, thn, els) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)
            
          val (thnPoint, graph2) = buildRec(graph1, scope + 1, OrderedSet(newPoint), thn)
          val (elsPoint, graph3) = buildRec(graph2, scope + 1, OrderedSet(newPoint), els)

          buildRec(graph3, scope + 1, OrderedSet(thnPoint, elsPoint), cond)

        // match -> next    (a single point: no mutable value flows through it)
        case e: MatchExpr if !symbols.containsMutableType(e) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)

          (newPoint, graph1)

        // rejected
        case e: MatchExpr =>
          throw UnsupportedConstructException(e)

        // lambda -> next    (the lambda body gets no point here)
        case e: Lambda =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)

          (newPoint, graph1)

        // while -> cond -> body -> while    (back edge; the condition and the body are one scope deeper)
        //          cond -> next             (loop exit)
        case e @ While(cond, body, _, _, _) =>
          val newPoint = ExpressionID(e)
          val (bodyPoint, graph1) = buildRec(graph, scope + 1, OrderedSet(newPoint), body)
          val (condPoint, graph2) = buildRec(graph1, scope + 1, OrderedSet(bodyPoint) ++ next, cond)

          val graph3 = graph2
            .withProgramPoint(scope, e)
            .withTransition(newPoint, condPoint)

          (newPoint, graph3)

        // body -> return -> exitpoint    (next is skipped)
        case e @ Return(body) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransition(newPoint, graph.exitpoint)

          buildRec(graph1, scope, OrderedSet(newPoint), body)

        // error    (no successor)
        case e: Error =>
          val newPoint = ExpressionID(e)
          val graph1 = graph.withProgramPoint(scope, e)

          (newPoint, graph1)

        // e1 -> ... -> en -> last -> block -> next
        case e @ Block(exprs, last) =>
          val newPoint = ExpressionID(e)
          val graph1 = graph
            .withProgramPoint(scope, e)
            .withTransitions(newPoint, next)

          (exprs :+ last).foldRight((newPoint, graph1)) { case (child, (next, graph)) =>
            buildRec(graph, scope + 1, OrderedSet(next), child)
          }

        // op1 -> ... -> opn -> e -> next    (singleton operands get no point; e alone when there is no other operand)
        case other =>
          val Deconstructor(operands, _) = other: @unchecked
          val expressions = operands.filterNot(isSingleton)
          val newPoint = ExpressionID(other)
          val graph1 = graph
            .withProgramPoint(scope, other)
            .withTransitions(newPoint, next)

          if (expressions.isEmpty) {
            return (newPoint, graph1)
          }

          expressions.foldRight((newPoint, graph1)) { case (child, (next, graph)) =>
            buildRec(graph, scope, OrderedSet(next), child)
          }
      }

      val entryLiteral = UnitLiteral()
      val exitLiteral = UnitLiteral()
      val entrypoint = ExpressionID(entryLiteral)
      val exitpoint = ExpressionID(exitLiteral)

      val initialGraph = HeapApproximationGraph(params ++ captured, captured, entrypoint, exitpoint, OrderedMap.empty, OrderedMap.empty, OrderedMap.empty)
        .withProgramPoint(baseScope, exitLiteral)

      val (bodyEntrypoint, graph) = buildRec(initialGraph, baseScope + 1, OrderedSet(exitpoint), e)

      graph
        .withProgramPoint(baseScope, entryLiteral)
        .withTransition(entrypoint, bodyEntrypoint)
        .computeOrdering
    }
  }
}
