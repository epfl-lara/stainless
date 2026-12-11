/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec
import scala.util.control.NoStackTrace

/** A question a heap cannot answer, with the facts that tell why. */
sealed abstract class HeapError extends Exception with NoStackTrace {
  /** Why the heap cannot answer, as a user reads it, one fact per line. */
  def facts: Seq[String]

  override def getMessage: String = facts.mkString("\n")
}

trait HeapApproximationPoints extends HeapApproximations {
  import s._

  /** A value that one of its own slots reaches back. */
  case class CyclicReach(slot: HeapSlot, value: HeapValue) extends HeapError {
    def facts: Seq[String] = {
      if (slot.owner == value) {
        return Seq(s"${value.asString} reaches itself through its ${slot.kind} `${slot.label}`")
      }

      Seq(s"${slot.asString} reaches ${value.asString} back")
    }
  }

  /** A value that two slots of a same value both reach. */
  case class SharedReach(first: HeapSlot, second: HeapSlot, reached: HeapValue) extends HeapError {
    def facts: Seq[String] = {
      val Seq(left, right) = Seq(first, second).sortBy(_.label)
      val slots =
        if (left.kind == right.kind) s"the ${left.kind}s `${left.label}` and `${right.label}`"
        else s"the ${left.kind} `${left.label}` and the ${right.kind} `${right.label}`"

      Seq(s"$slots of ${first.owner.asString} both reach ${reached.asString}")
    }
  }

  /** An opaque location that hides part of a graph. */
  case class OpaqueInside(location: HeapOpaqueLocation) extends HeapError {
    def facts: Seq[String] = Seq(s"part of it is ${location.asString}")
  }

  /** An opaque location that `reached` may be reached from, which the variables `holders` hold otherwise: the paths through it cannot
   * be listed.
   */
  case class OpaqueAbove(location: HeapOpaqueLocation, reached: Seq[HeapValue], holders: Seq[HeapVariable]) extends HeapError {
    def facts: Seq[String] = {
      val subject = reached.map(_.asString).toSeq.distinct.sorted.mkString(" and ")
      val relation = s"may also be reached from ${location.asString}"

      if (holders.isEmpty) {
        return Seq(s"$subject $relation")
      }

      Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} ${if (holders.size == 1) "holds" else "hold"} $subject", s"it $relation")
    }
  }

  /** An element that `reached` is reachable from, which the variables `holders` hold otherwise, and whose elements the collections
   * `sharers` point to too: whether they hold it cannot be told.
   */
  case class HiddenElement(element: HeapElement, reached: Seq[HeapValue], holders: Seq[HeapVariable], sharers: Seq[HeapValue]) extends HeapError {
    def facts: Seq[String] = {
      val isOriginal = reached match {
        case Seq(HeapOriginalValue(slot)) => slot == element
        case _ => false
      }
      val subject = reached.map(_.asString).toSeq.distinct.sorted.mkString(" and ")
      val relation = if (isOriginal) s"is held by ${element.asString}" else s"is reachable from ${element.asString}"
      val shared = s"${element.owner.elements.asString} are also those of ${sharers.map(_.asString).toSeq.distinct.sorted.mkString(" and ")}, so which of them holds it cannot be told"

      if (holders.isEmpty) {
        return Seq(s"$subject $relation", shared)
      }

      Seq(s"${holders.map(_.asString).toSeq.distinct.sorted.mkString(" and ")} ${if (holders.size == 1) "holds" else "hold"} $subject", s"it $relation too", shared)
    }
  }

  /** A path whose step `step`, counted from its variable, may denote any of `alternatives`. */
  case class AmbiguityError(dependency: HeapTargetDependency, step: Int, alternatives: Seq[HeapValue]) extends HeapError {
    def facts: Seq[String] = Seq(
      s"${HeapAccessor.asString(dependency.variable, dependency.accessors.take(step))} may denote ${alternatives.map(_.asString).toSeq.distinct.sorted.mkString(" or ")}",
      s"so whether ${dependency.asString} holds ${dependency.target.asString} cannot be told"
    )
  }

  /** An element indexed by `variables`, which go out of scope, that the paths `holders` still reach. */
  case class DanglingIndex(element: HeapElement, variables: Seq[Identifier], holders: Seq[HeapTargetDependency]) extends HeapError {
    def facts: Seq[String] = {
      val indexed = s"${element.asString} is indexed by ${variables.map(HeapVariable(_).asString).toSeq.distinct.sorted.mkString(" and ")}"

      if (holders.isEmpty) {
        return Seq(indexed)
      }

      val paths = holders.map(_.asString).distinct

      Seq(indexed, s"${paths.toSeq.distinct.sorted.mkString(" and ")} still ${if (paths.size == 1) "reaches" else "reach"} it")
    }
  }

  /** The part of a heap that `root` reaches: the registered objects reached from it, and their references. */
  case class HeapObjectGraph(root: HeapObject, objects: Set[HeapObject], references: HeapReferences) {
    /** The slots of each value of the graph: its fields, tuple components or elements. */
    private lazy val slots: Map[HeapValue, Seq[HeapSlot]] =
      objects.toSeq
        .collect { case slot: HeapSlot => slot.owner -> slot }
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

    /** The slots registered under each object: the slots of a value, or the elements of an element set. */
    private lazy val children: Map[HeapObject, Seq[HeapSlot]] =
      objects.toSeq
        .collect { case slot: HeapSlot => slot.parent -> slot }
        .orderedGroupMap(_._1)(_._2)
        .withDefaultValue(Seq.empty)

    /** Every value the graph reaches, with the conditions under which it does. */
    lazy val targets: HeapTargetSet = {
      def reachFrom(value: HeapValue, visiting: Set[HeapValue]): HeapTargetSet = {
        if (visiting(value)) {
          return HeapTargetSet(OrderedSet.empty)
        }

        val children = HeapTargetSet.from(slots(value).flatMap(resolveTargets(_).targets))
        val reached = children.flatMap(child => reachFrom(child, visiting + value))

        HeapTargetSet.from(HeapTargetSet.of(value).targets ++ reached.targets)
      }

      resolveTargets(root).flatMap(reachFrom(_, OrderedSet.empty))
    }

    /** Whether an opaque location hides part of the graph. */
    lazy val isOpaque: Boolean = objects.exists(_.isOpaque)

    /** Whether a collection of the graph shares its elements with another one. */
    lazy val isShared: Boolean = targets.values.exists(value => references(value).toSet.size > 1)

    private lazy val treeErrors: LazyList[HeapError] = {
      val opaque = LazyList.from(objects).collect { case location: HeapOpaqueLocation => OpaqueInside(location) }
      val entangled = LazyList.from(targets.targets).flatMap { target =>
        val reachable = slots(target.value).map(slot => slot -> subgraph(slot).targets.restrict(target.conditions))

        val cyclic = reachable.collect { case (slot, reached) if reached.values.contains(target.value) => CyclicReach(slot, target.value) }
        val overlapping = reachable.combinations(2).flatMap { case Seq((first, firstReached), (second, secondReached)) =>
          firstReached.intersect(secondReached).values.map(SharedReach(first, second, _))
        }

        cyclic ++ overlapping
      }

      opaque #::: entangled
    }

    /** Whether what `root` reaches is a tree: no value reaches itself, no two slots of a value reach a common object, and no opaque location hides part of it. */
    lazy val isTree: Boolean = treeErrors.isEmpty

    /** Throws why what `root` reaches is not a tree, if it is not. */
    def ensureIsTree(): Unit = treeErrors.sortBy(_.getMessage).headOption.foreach(error => throw error)

    /** The part of this graph that `root` reaches. */
    def subgraph(root: HeapObject): HeapObjectGraph = copy(root = root)

    /** This graph cut down to what it shares with `other`, which its root may hold instead: the slots both have, each holding the
     * intersection of what they hold there, and the least upper bound of both types. A collection keeps none of its elements.
     */
    def intersect(other: HeapObjectGraph)(using symbols: Symbols): HeapObjectGraph = {
      val nothing = (OrderedSet.empty[HeapObject], OrderedMap.empty[HeapValue, Type])

      def typeOf(content: HeapObject): Type = content match {
        case value: HeapValue => value.resolveType
        case _ => Untyped
      }

      def counterpartOf(counterpart: HeapObject, slot: HeapSlot): Option[HeapSlot] = counterpart match {
        case value: HeapValue => Some(HeapSlot(value, slot.accessor)).filter(other.objects)
        case _ => None
      }

      def merge(first: (Set[HeapObject], Map[HeapValue, Type]), second: (Set[HeapObject], Map[HeapValue, Type])): (Set[HeapObject], Map[HeapValue, Type]) = {
        val types = second._2.foldLeft(first._2) { case (types, (value, tpe)) =>
          types.updated(value, types.get(value).fold(tpe)(symbols.leastUpperBound(_, tpe)))
        }

        (first._1 ++ second._1, types)
      }

      def lostFrom(content: HeapObject, counterpart: HeapObject): (Set[HeapObject], Map[HeapValue, Type]) = content match {
        case collection: HeapValue if objects(collection.elements) =>
          (reachable(collection) - collection - collection.elements, OrderedMap.empty)

        case value: HeapValue =>
          val widened = (OrderedSet.empty[HeapObject], OrderedMap(value -> symbols.leastUpperBound(value.resolveType, typeOf(counterpart))))

          slots(value)
            .map { slot =>
              counterpartOf(counterpart, slot).fold((reachable(slot), OrderedMap.empty[HeapValue, Type])) { otherSlot =>
                contentsOf(slot).toSeq
                  .flatMap(content => other.contentsOf(otherSlot).toSeq.map(lostFrom(content, _)))
                  .foldLeft(nothing)(merge)
              }
            }
            .foldLeft(widened)(merge)

        case _ => nothing
      }

      val (lost, types) = contentsOf(root).toSeq
        .flatMap(content => other.contentsOf(other.root).toSeq.map(lostFrom(content, _)))
        .foldLeft(nothing)(merge)
      val widened: Map[HeapObject, HeapObject] = types.collect {
        case (instance: HeapInstance, tpe) if instance.tpe != tpe => instance -> instance.copy(tpe = tpe)
        case (tuple: HeapTuple, tpe) if tuple.tpe != tpe => tuple -> tuple.copy(tpe = tpe)
      }

      without(lost).renamed(widened)
    }

    /** What `source` holds once locations are followed. */
    private def contentsOf(source: HeapObject): Set[HeapObject] = source match {
      case value: HeapValue => OrderedSet(value)
      case location: HeapLocation => dereference(ExactHeapReference(location), OrderedSet.empty).toSet
      case holder => dereference(references(holder), OrderedSet.empty).toSet
    }

    /** The objects of this graph that `node` reaches, through references and slots, itself included. */
    private def reachable(node: HeapObject): Set[HeapObject] = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ references(node).toSet.filter(objects) ++ children(node), reached + node)
      }

      reach(List(node), OrderedSet.empty)
    }

    /** This graph without `removed`, nor the references to them. */
    private def without(removed: Set[HeapObject]): HeapObjectGraph =
      copy(objects = objects -- removed, references = references.prune(removed))

    /** This graph with its objects replaced as given by `substitution`. */
    private def renamed(substitution: Map[HeapObject, HeapObject]): HeapObjectGraph =
      HeapObjectGraph(root.substitute(substitution), objects.map(_.substitute(substitution)), references.substitute(substitution))

    /** What `root` points to, then what is reached from there through `accessors`, step by step. */
    def resolvePath(accessors: Seq[HeapAccessor]): HeapTargetSet =
      accessors.foldLeft(resolveTargets(root)) { (owners, accessor) =>
        owners.flatMap(owner => resolveTargets(HeapSlot(owner, accessor)))
      }

    /** What `source` points to, directly or through locations. */
    private def resolveTargets(source: HeapObject): HeapTargetSet = source match {
      case value: HeapValue => HeapTargetSet.of(value)
      case _ => dereference(references(source), OrderedSet.empty).toTargets
    }

    /** `reference` with every location replaced by what it points to, except the opaque locations. */
    private def dereference(reference: HeapReference, visited: Set[HeapLocation]): HeapReference = reference match {
      case ExactHeapReference(_: HeapOpaqueLocation) =>
        reference

      case ExactHeapReference(location: HeapLocation) if visited(location) =>
        NoHeapReference

      case ExactHeapReference(location: HeapLocation) =>
        dereference(references(location), visited + location)

      case AmbiguousHeapReference(targets) =>
        targets.foldLeft(NoHeapReference: HeapReference)((result, target) => result.union(dereference(ExactHeapReference(target), visited)))

      case ConditionalHeapReference(condition, thenn, elze) =>
        HeapReference.conditional(condition, dereference(thenn, visited), dereference(elze, visited))

      case _ =>
        reference
    }
  }

  /** A path from `variable` to `target`, through `slots`, each read from the value the step before holds, under `condition`. */
  case class HeapTargetDependency(variable: Identifier, slots: Seq[HeapSlot], target: HeapObject, condition: HeapTargetCondition) {
    /** The steps of the path from its variable. */
    def accessors: Seq[HeapAccessor] = slots.map(_.accessor)

    /** The path, as written in the source. */
    def asString: String = HeapAccessor.asString(variable, accessors)

    /** Whether the variable holds the target itself, through no slot. */
    def isDirect: Boolean = slots.isEmpty

    /** The values the path goes through or ends at. */
    def values: Set[HeapValue] = target match {
      case value: HeapValue => slots.map(_.owner).toOrderedSet + value
      case _ => slots.map(_.owner).toOrderedSet
    }

    /** Whether `other` starts with this path: the same variable, then the accessors of this path. */
    def isPrefixOf(other: HeapTargetDependency): Boolean =
      variable == other.variable && other.accessors.startsWith(accessors)

    /** Whether `heapObject` is on this path: a value it goes through or ends at, its variable, or a slot it goes through. */
    def isReachable(heapObject: HeapObject): Boolean = heapObject match {
      case value: HeapValue => values(value)
      case HeapVariable(identifier) => variable == identifier
      case slot: HeapSlot => slots.contains(slot)
      case _ => false
    }
  }

  /** All the paths to some objects. */
  type HeapTargetDependencySet = Set[HeapTargetDependency]

  /** The part of `heap` above `graph`: the paths from the variables to each object of `graph`, each under a single conjunction.
   *
   * A value is reached through any location that may hold it: a step that may also hold other values makes the path ambiguous (see
   * `isAmbiguous`). A location is reached only where it is designated exactly, through steps that are not ambiguous, so that the
   * paths to it hold the same object. A slot is reached through its owner, and an element set through the collections pointing to it.
   */
  class HeapObjectDependencyGraph(heap: HeapPointApproximation, graph: HeapObjectGraph) {
    /** The objects of `graph` and those above them: what points to each, the parent of each slot. */
    lazy val objects: Set[HeapObject] = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ sourcesOf(node), reached + node)
      }

      reach(graph.objects.toList, OrderedSet.empty)
    }

    /** The paths to every object of `graph`. Throws `OpaqueAbove` when an opaque location is above one of them, as the paths through
     * it cannot be listed, and `HiddenElement` when one is reached through an element that a collection other than its owner points
     * to, as whether that collection sees it cannot be told.
     */
    lazy val dependencies: HeapTargetDependencySet = resolveDependencies.getOrElse(throw obstacle)

    /** Whether some step of `dependency` may hold other values than the one the path goes through, under its condition. */
    def isAmbiguous(dependency: HeapTargetDependency): Boolean = ambiguityOf(dependency).isDefined

    /** Throws why `dependency` is ambiguous, if it is. */
    def ensureNotAmbiguous(dependency: HeapTargetDependency): Unit = ambiguityOf(dependency).foreach(error => throw error)

    /** The paths to the values of `targets`, each under its own condition and one under which `targets` holds the value it ends at. */
    def dependenciesOn(targets: HeapTargetSet): Seq[HeapTargetDependency] =
      dependencies.toSeq.flatMap { dependency =>
        dependency.target match {
          case value: HeapValue =>
            targets.conditionsOf(value).toSeq
              .filterNot(dependency.condition.isDisjoint)
              .map(condition => dependency.copy(condition = dependency.condition.and(condition)))

          case _ =>
            Seq.empty
        }
      }

    private def ambiguityOf(dependency: HeapTargetDependency): Option[AmbiguityError] = {
      val holders = HeapVariable(dependency.variable) +: dependency.slots
      val held = dependency.slots.map(_.owner) :+ dependency.target

      holders.zip(held).zipWithIndex.view
        .collect { case ((holder, _: HeapValue), step) => step -> heap.dereference(heap.references(holder)).toTargets.restrict(OrderedSet(dependency.condition)) }
        .collectFirst { case (step, targets) if !targets.isDisjoint => AmbiguityError(dependency, step, targets.values.toSeq) }
    }

    private def obstacle: HeapError = {
      def variablesHolding(values: Seq[HeapValue]): Seq[HeapVariable] =
        heap.variables.toSeq.filter(variable => heap.resolveValues(variable).exists(values.contains))

      val reached = graph.targets.values.toOrderedSet
      val opaque = objects.toSeq
        .flatMap(sourcesOf)
        .collect { case location: HeapOpaqueLocation => OpaqueAbove(location, reached.toSeq, variablesHolding(reached.toSeq)) }

      val hidden = objects.toSeq.collect { case element: HeapElement if isHidden(element) =>
        val fromElement = heap.resolveObjectGraph(element).targets.values.filter(reached).toSeq
        val held = if (fromElement.isEmpty) reached.toSeq else fromElement

        HiddenElement(element, held, variablesHolding(held), sharersOf(element))
      }

      opaque.sortBy(_.getMessage).headOption
        .orElse(hidden.sortBy(_.getMessage).headOption)
        .getOrElse(throw new IllegalStateException(s"the dependencies of ${graph.root} fail with no obstacle above it"))
    }

    private def resolveDependencies: Option[HeapTargetDependencySet] = {
      if (objects.exists(node => sourcesOf(node).exists(_.isOpaque))) {
        return None
      }

      graph.objects.foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, heapObject) =>
        for {
          dependencies <- found
          reached <- dependenciesOf(heapObject)
        } yield dependencies ++ reached
      }
    }

    private def sourcesOf(node: HeapObject): Set[HeapObject] = node match {
      case slot: HeapSlot => OrderedSet(slot.parent)
      case _ => heap.references.sourcesOf(node)
    }

    private def dependenciesOf(heapObject: HeapObject): Option[HeapTargetDependencySet] = heapObject match {
      case variable @ HeapVariable(identifier) =>
        Some(OrderedSet(HeapTargetDependency(identifier, Seq.empty, variable, HeapTargetCondition.always)))

      case value: HeapValue =>
        valueDependencies(value, OrderedSet.empty)

      case element: HeapElement if isHidden(element) =>
        None

      case slot: HeapSlot =>
        valueDependencies(slot.owner, OrderedSet.empty).map(extended(_, Seq(slot), slot, OrderedSet(HeapTargetCondition.always)))

      case elements: HeapElements =>
        heap.references.parentsOf(elements).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) {
          case (found, collection: HeapValue) =>
            for {
              dependencies <- found
              owned <- valueDependencies(collection, OrderedSet.empty)
            } yield dependencies ++ extended(owned, Seq.empty, elements, designations(heap.references(collection), elements, isExact = false))

          case (found, _) =>
            found
        }

      case location: HeapLocation =>
        locationDependencies(location, OrderedSet(location))
    }

    private def valueDependencies(value: HeapValue, visiting: Set[HeapValue]): Option[HeapTargetDependencySet] =
      holdersOf(value).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, holder) =>
        val conditions = heap.dereference(heap.references(holder)).toTargets.conditionsOf(value)

        holder match {
          case _ if conditions.isEmpty =>
            found

          case HeapVariable(identifier) =>
            found.map(_ ++ conditions.map(HeapTargetDependency(identifier, Seq.empty, value, _)))

          case element: HeapElement if isHidden(element) =>
            None

          case slot: HeapSlot if !visiting(slot.owner) =>
            for {
              dependencies <- found
              owned <- valueDependencies(slot.owner, visiting + value)
            } yield dependencies ++ extended(owned, Seq(slot), value, conditions)

          case _ =>
            found
        }
      }

    private def locationDependencies(location: HeapLocation, visiting: Set[HeapLocation]): Option[HeapTargetDependencySet] =
      heap.references.sourcesOf(location).foldLeft(Option(OrderedSet.empty[HeapTargetDependency])) { (found, source) =>
        val conditions = designations(heap.references(source), location, isExact = true)

        source match {
          case _ if conditions.isEmpty =>
            found

          case HeapVariable(identifier) =>
            found.map(_ ++ conditions.map(HeapTargetDependency(identifier, Seq.empty, location, _)))

          case outer: HeapLocation if !visiting(outer) =>
            for {
              dependencies <- found
              designating <- locationDependencies(outer, visiting + outer)
            } yield dependencies ++ extended(designating, Seq.empty, location, conditions)

          case element: HeapElement if isHidden(element) =>
            None

          case slot: HeapSlot =>
            for {
              dependencies <- found
              owned <- valueDependencies(slot.owner, OrderedSet.empty)
            } yield dependencies ++ extended(owned.filterNot(isAmbiguous), Seq(slot), location, conditions)

          case _ =>
            found
        }
      }

    private def holdersOf(target: HeapObject): Set[HeapHolder] = {
      def holdersFrom(node: HeapObject, visited: Set[HeapObject]): Set[HeapHolder] =
        heap.references.sourcesOf(node).flatMap {
          case location: HeapLocation if visited(location) => OrderedSet.empty
          case location: HeapLocation => holdersFrom(location, visited + location)
          case holder: HeapHolder => OrderedSet(holder)
          case _ => OrderedSet.empty
        }

      holdersFrom(target, OrderedSet.empty)
    }

    private def isHidden(element: HeapElement): Boolean =
      sharersOf(element).nonEmpty

    private def sharersOf(element: HeapElement): Seq[HeapValue] =
      heap.references.parentsOf(element.parent).toSeq.collect { case value: HeapValue if value != element.owner => value }

    private def designations(reference: HeapReference, target: HeapObject, isExact: Boolean): Set[HeapTargetCondition] = reference match {
      case ExactHeapReference(`target`) =>
        OrderedSet(HeapTargetCondition.always)

      case AmbiguousHeapReference(targets) if !isExact && targets(target) =>
        OrderedSet(HeapTargetCondition.always)

      case ConditionalHeapReference(choice, thenn, elze) =>
        designations(thenn, target, isExact).map(HeapTargetCondition(Seq(choice -> true)).and(_)) ++
          designations(elze, target, isExact).map(HeapTargetCondition(Seq(choice -> false)).and(_))

      case _ =>
        OrderedSet.empty
    }

    private def extended(dependencies: HeapTargetDependencySet, slots: Seq[HeapSlot], target: HeapObject, conditions: Set[HeapTargetCondition]): HeapTargetDependencySet =
      for {
        dependency <- dependencies
        condition <- conditions
        if !dependency.condition.isDisjoint(condition)
      } yield HeapTargetDependency(dependency.variable, dependency.slots ++ slots, target, dependency.condition.and(condition))
  }

  case class HeapPointApproximation(
    scope: Int,
    
    objects: Map[HeapObject, HeapScopedObject],
    references: HeapReferences,

    results: Map[ExpressionID, HeapLocation]
  ) {
    /** The objects registered under each object: slots under their owner or element set, element sets under their collection. */
    private lazy val children: Map[HeapObject, Set[HeapObject]] =
      objects.keySet.toSeq
        .collect {
          case slot: HeapSlot => slot.parent -> (slot: HeapObject)
          case elements: HeapElements => (elements.owner: HeapObject) -> (elements: HeapObject)
        }
        .orderedGroupMap(_._1)(_._2)
        .map { case (parent, children) => parent -> children.toOrderedSet }
        .withDefaultValue(OrderedSet.empty)

    /** Every object kept alive by the variables in scope and the pending expression results. An original location keeps alive what
     * its slot is registered under: the slot is what it stands for, and must stay to be read again as the same object.
     */
    private lazy val liveObjects: Set[HeapObject] = {
      def reachFrom(visited: Set[HeapObject], heapObject: HeapObject): Set[HeapObject] = {
        if (visited(heapObject)) {
          return visited
        }

        val slotParent = heapObject match {
          case originalLocation: HeapOriginalLocation => OrderedSet(originalLocation.slot.parent)
          case _ => OrderedSet.empty[HeapObject]
        }

        (references(heapObject).toSet ++ children(heapObject) ++ slotParent).foldLeft(visited + heapObject)(reachFrom)
      }

      val roots = variables.filter(variable => objects(variable).scope <= scope) ++ results.values

      roots.foldLeft(OrderedSet.empty[HeapObject])(reachFrom)
    }

    /** The objects nothing keeps alive anymore, variables out of scope included. */
    private lazy val deadObjects: Set[HeapObject] = objects.keySet -- liveObjects

    /** Whether nothing is registered. */
    def isEmpty: Boolean = objects.isEmpty

    /** Whether `heapObject` is registered. */
    def contains(heapObject: HeapObject): Boolean = objects.contains(heapObject)

    /** The registered variables. */
    def variables: Set[HeapVariable] =
      objects.keySet.collect { case variable: HeapVariable => variable }

    /** The values `holder` resolves to. */
    def resolveValues(holder: HeapObject): Set[HeapValue] =
      references.resolve(holder).collect { case value: HeapValue => value }

    /** The elements of `collection` that the heap knows about: those registered under its element set. */
    def resolveElements(collection: HeapValue): Seq[HeapElement] =
      children(collection.elements).toSeq.collect { case element: HeapElement => element }

    /** The slots of `value` that the heap knows about: its fields, tuple components or elements. */
    def resolveSlots(value: HeapValue): Seq[HeapSlot] =
      (children(value) ++ children(value.elements)).toSeq.collect { case slot: HeapSlot => slot }

    /** Registers `heapObject` at the current scope. */
    private def withObject(heapObject: HeapObject): HeapPointApproximation = {
      if (contains(heapObject)) {
        return this
      }

      copy(objects = objects + (heapObject -> HeapScopedObject(scope, heapObject)))
    }

    /** Registers the collection of type `tpe` created at `site`, with its own element set, unless it already is: it keeps the element
     * sets it shares.
     */
    def withCollection(site: ExpressionID, tpe: Type): (HeapCollection, HeapPointApproximation) = {
      val collection = HeapCollection(site, tpe)

      (collection, withObject(collection).withElements(collection))
    }

    /** Registers the element set of `collection`, which points to it, unless it already is: an original gets one once used as a
     * collection.
     */
    def withElements(collection: HeapValue): HeapPointApproximation = {
      if (contains(collection.elements)) {
        return this
      }

      withObject(collection.elements).withReference(collection, ExactHeapReference(collection.elements))
    }

    /** Registers the location of the immutable value written at `site`: it holds no object, but is distinct for each write. */
    def withImmutableLocation(site: ExpressionID): (HeapLocation, HeapPointApproximation) = {
      val location = HeapValueLocation(site)

      (location, withLocation(location))
    }

    /** Registers the value created at `site`, of the kind given by `tpe`, unless it already is. */
    def withValue(site: ExpressionID, tpe: Type)(using Symbols): (HeapValue, HeapPointApproximation) = HeapValue(site, tpe) match {
      case _: HeapCollection => withCollection(site, tpe)
      case value => (value, withObject(value))
    }

    /** Registers `slot`, unless it already is: its owner must be registered, and gets its element set for an element. */
    def withSlot(slot: HeapSlot): HeapPointApproximation = {
      val withParent = slot match {
        case element: HeapElement if contains(element.owner) => withElements(element.owner)
        case _ => this
      }

      if (!withParent.contains(slot.parent)) {
        throw new IllegalStateException(s"the owner of $slot is not registered")
      }

      withParent.withObject(slot)
    }

    /** Registers `location`, the location of an expression or an opaque one, unless it already is. */
    def withLocation(location: HeapLocation): HeapPointApproximation =
      withObject(location)

    /** Declares a variable pointing to `reference`. */
    def withDeclareVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation = {
      val variable = HeapVariable(identifier)

      withObject(variable)
        .withReference(variable, reference)
    }

    /** Makes a declared variable point to `reference`. */
    def withAssignVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation =
      withReference(HeapVariable(identifier), reference)

    /** Declares a variable again, at the current scope, pointing to `reference`. */
    def withReassignVariable(identifier: Identifier, reference: HeapReference): HeapPointApproximation =
      withoutObject(Seq(HeapVariable(identifier)))
        .withDeclareVariable(identifier, reference)

    /** What a variable points to. */
    def resolveVariable(identifier: Identifier): HeapReference =
      references(HeapVariable(identifier))

    /** Keeps the variables in `identifiers`, and the other variables and pending results that share an object with what is kept,
     * all at the current scope.
     */
    def withRestriction(identifiers: Set[Identifier])(using Symbols): HeapPointApproximation = {
      def reached(source: HeapObject): Set[HeapValue] = resolveObjectGraph(source).targets.values

      val (parameters, others) = variables.partition(variable => identifiers(variable.identifier))
      val candidates: Set[HeapObject] = others ++ results.values

      @tailrec
      def connected(kept: Set[HeapObject]): Set[HeapObject] = {
        val shared = kept.flatMap(reached)
        val aliases = (candidates -- kept).filter(candidate => reached(candidate).exists(shared))

        if (aliases.isEmpty) {
          return kept
        }

        connected(kept ++ aliases)
      }

      val kept = connected(parameters.toOrderedSet)
      val rescoped = kept
        .collect { case variable: HeapVariable => variable }
        .foldLeft(objects)((objects, variable) => objects.updated(variable, HeapScopedObject(scope, variable)))
        
      val keptResults = results.filter { case (_, location) => kept(location) }

      copy(objects = rescoped, results = keptResults)
        .withoutObject((candidates -- kept).collect { case variable: HeapVariable => variable })
        .finalize(scope)
    }

    /** Makes the variables `identifiers` point to nothing, keeping them declared. */
    def withoutReferencesOf(identifiers: Set[Identifier]): HeapPointApproximation =
      identifiers.foldLeft(this)((heap, identifier) => heap.withReference(HeapVariable(identifier), NoHeapReference))

    /** Makes `source`, which is registered, point to `reference`, whose original locations must be registered. */
    def withReference(source: HeapObject, reference: HeapReference): HeapPointApproximation = {
      if (!contains(source)) {
        throw new IllegalStateException(s"$source is updated but not registered")
      }

      reference.toSet
        .collectFirst { case location: HeapOriginalLocation if !contains(location) => location }
        .foreach(location => throw new IllegalStateException(s"$source is updated to $location, which is not registered"))

      copy(references = references.updated(source, reference))
    }

    /** Registers the original locations `reference` points to that are not yet, each with the original of its slot, first seen at `site`;
     * a slot of immutable type holds no object, and its original location points to nothing, as the location of an immutable value.
     */
    def withOriginal(site: ExpressionID, reference: HeapReference)(using symbols: Symbols): HeapPointApproximation =
      reference.toSet.foldLeft(this) {
        case (heap, location @ HeapOriginalLocation(slot)) if !heap.contains(location) && slot.tpe != Untyped && !symbols.isMutableType(slot.tpe) =>
          heap.withObject(location)

        case (heap, location @ HeapOriginalLocation(slot)) if !heap.contains(location) =>
          val original = HeapOriginalValue(slot)(site)

          heap.withObject(location).withObject(original).withReference(location, ExactHeapReference(original))

        case (heap, _) => heap
      }

    /** Registers the original locations that some reference points to, as joining heaps at `site` makes the defaults of one explicit. */
    private def withOriginalTargets(site: ExpressionID)(using Symbols): HeapPointApproximation =
      references.sources.foldLeft(this)((heap, source) => heap.withOriginal(site, heap.references(source)))

    /** Makes an element of `head` point to `reference`. */
    def withAssignElement(head: HeapCollection, index: Expr, reference: HeapReference): HeapPointApproximation = {
      val slot = HeapElement(head, ElementAccessor(index))

      withSlot(slot).withReference(slot, reference)
    }

    /** Unregisters `heapObjects` and drops their references. */
    def withoutObject(heapObjects: Iterable[HeapObject]): HeapPointApproximation = {
      val removed = heapObjects.toOrderedSet

      copy(objects = objects -- removed, references = references.prune(removed))
    }

    /** Records `reference` as the result of `target`: the location it is, or a new location pointing to it. */
    def withExpressionResult(target: Expr, reference: HeapReference): HeapPointApproximation = {
      val site = ExpressionID(target)

      reference match {
        case ExactHeapReference(location: HeapLocation) =>
          copy(results = results + (site -> location))

        case _ =>
          val location = HeapValueLocation(site)

          withLocation(location)
            .withReference(location, reference)
            .copy(results = results + (site -> location))
      }
    }

    /** The reference to the location of the result recorded at `site`, or to nothing when none is. */
    def resolveResult(site: ExpressionID): HeapReference =
      results
        .get(site)
        .fold(NoHeapReference: HeapReference)(ExactHeapReference(_))

    /** Forgets the results recorded at `sites`. */
    def withoutResults(sites: Set[ExpressionID]): HeapPointApproximation =
      copy(results = results -- sites)

    /** Forgets the results recorded for `e` and its subexpressions. */
    def withoutResults(e: Expr): HeapPointApproximation =
      withoutResults(exprOps.collect[ExpressionID](inner => OrderedSet(ExpressionID(inner)))(e))

    /** The same heap, at `scope`. */
    def withScope(scope: Int): HeapPointApproximation =
      copy(scope = scope)

    /** The heap at `scope` in canonical form, without what nothing keeps alive: see `normalize` and `prune`. */
    def finalize(scope: Int)(using Symbols): HeapPointApproximation =
      normalize.prune(scope)

    /** The heap in canonical form: each object that may point to several targets points to a single one when it can, until none
     * can, as resolving one object can make another resolvable.
     *
     * A collection gets back its own element set only, when it is the only collection still pointing to the element sets of others
     * it points to, and each of their elements is either hidden by an element of its own at the same index, or closed.
     *
     * Any other object points to the intersection of what some of its targets hold (see `HeapObjectGraph.intersect`) instead of
     * them: those that are trees, so that what they share can be told slot by slot, and that nothing but the object reaches into.
     * Each choice of a conditional reference is normalized on its own: the targets the other choices still point to keep what they
     * reach, and none of them is the one the intersection is built from, as building it rewrites that target.
     *
     * The intersection is built from the target created the fewest loop iterations back, which it keeps. Keeping an older one would
     * move it one more iteration back at each pass over a loop that contains the choice, as when a call in the loop may or may not
     * replace an object, until the loop head reaches it at two levels and collapses it (see `collapseIterations`).
     */
    @tailrec
    private def normalize(using symbols: Symbols): HeapPointApproximation = {
      def normalizeCollection(heap: HeapPointApproximation, collection: HeapValue): HeapPointApproximation = {
        val collectionElements = collection.elements
        val collectionAccessors = heap.resolveElements(collection).map(_.accessor).toOrderedSet
        val collectionExternalElements = heap.references(collection).toSet.collect {
          case elements: HeapElements if elements != collectionElements => elements
        }

        def isForgettable(element: HeapElement): Boolean = {
          val below = heap.resolveObjectGraph(element)

          collectionAccessors(element.accessor) || (heap.isClosed(below) && !below.isOpaque)
        }

        val forgottenElements = collectionExternalElements
          .filter(elements => heap.references.parentsOf(elements).size == 1)
          .filter(elements => heap.resolveElements(elements.owner).forall(isForgettable))

        if (forgottenElements.isEmpty) {
          return heap
        }

        heap.withoutObject(forgottenElements ++ forgottenElements.flatMap(elements => heap.resolveElements(elements.owner)))
      }

      def containsAmbiguity(reference: HeapReference): Boolean = reference match {
        case _: AmbiguousHeapReference => true
        case ConditionalHeapReference(_, thenn, elze) => containsAmbiguity(thenn) || containsAmbiguity(elze)
        case _ => false
      }

      /** The number of loop iterations back that `target` was created, as its site tells. */
      def iterationsBack(target: HeapObject): Int = target match {
        case HeapValueLocation(site) => site.contexts.count(_.isIteration)
        case _ => 0
      }

      def normalizeTargets(heap: HeapPointApproximation, targets: Set[HeapObject], kept: Set[HeapObject]): (HeapPointApproximation, HeapReference) = {
        val unchanged = (heap, HeapReference.union(targets.map(ExactHeapReference(_))))
        val alternatives = targets
          .map(heap.resolveObjectGraph)
          .filter(target => target.isTree && heap.isClosed(target))
          .toSeq
          .sortBy(target => (kept(target.root), target.root.isInstanceOf[HeapOriginalLocation], iterationsBack(target.root)))

        if (alternatives.isEmpty || kept(alternatives.head.root)) {
          return unchanged
        }

        val intersection = alternatives.reduce(_.intersect(_))
        val keptObjects = kept.flatMap(target => heap.resolveObjectGraph(target).objects)
        val deadObjects = alternatives.flatMap(_.objects).toOrderedSet -- intersection.objects -- keptObjects

        val prunedHeap = heap.withoutObject(deadObjects)
        val registered = intersection.objects.foldLeft(prunedHeap)((heap, o) => heap.withObject(o))
        val withIntersection = intersection.references.sources
          .foldLeft(registered)((heap, source) => heap.withReference(source, intersection.references(source)))

        (withIntersection, HeapReference.union((targets -- alternatives.map(_.root) + intersection.root).map(ExactHeapReference(_))))
      }

      def normalizeReference(heap: HeapPointApproximation, reference: HeapReference, kept: Set[HeapObject]): (HeapPointApproximation, HeapReference) = reference match {
        case AmbiguousHeapReference(targets) =>
          normalizeTargets(heap, targets, kept)

        case ConditionalHeapReference(condition, thenn, elze) =>
          val (thenHeap, normalizedThenn) = normalizeReference(heap, thenn, kept ++ elze.toSet)
          val (elzeHeap, normalizedElze) = normalizeReference(thenHeap, elze, kept ++ normalizedThenn.toSet)

          (elzeHeap, HeapReference.conditional(condition, normalizedThenn, normalizedElze))

        case other =>
          (heap, other)
      }

      def normalizeValue(heap: HeapPointApproximation, holder: HeapObject): HeapPointApproximation = {
        val reference = heap.references(holder)
        val (normalizedHeap, normalizedReference) = normalizeReference(heap, reference, OrderedSet.empty)

        if (normalizedReference == reference) {
          return heap
        }

        normalizedHeap.withReference(holder, normalizedReference)
      }

      val normalized = references.sources.foldLeft(this) { (heap, holder) =>
        (holder, heap.references(holder)) match {
          case _ if holder.isOpaque => heap
          case (collection: HeapValue, _: AmbiguousHeapReference) => normalizeCollection(heap, collection)
          case (_: HeapValue, _) => heap
          case (_, reference) if containsAmbiguity(reference) => normalizeValue(heap, holder)
          case _ => heap
        }
      }

      if (normalized == this) {
        return this
      }

      normalized.normalize
    }

    /** Whether `graph` is reached only through its root, which a single object holds: nothing else reaches below the root, no pending
     * result points into the graph, and the root is not reached back through a cycle. The sources in `ignored` do not count.
     */
    private def isClosed(graph: HeapObjectGraph, ignored: Iterable[HeapObject] = Seq.empty): Boolean = {
      def sourcesOf(node: HeapObject): Set[HeapObject] = references.sourcesOf(node) -- ignored

      val root = graph.root
      val region = graph.objects - root
      val rootSources = sourcesOf(root)

      def isBelow(source: HeapObject): Boolean = source match {
        case slot: HeapSlot => region(slot.owner)
        case _ => region(source)
      }

      val isReentered = rootSources.exists(isBelow) || (root match {
        case slot: HeapSlot => region(slot.owner)
        case _ => false
      })

      rootSources.size <= 1 &&
        !isReentered &&
        !results.valuesIterator.exists(graph.objects) &&
        region.forall(node => sourcesOf(node).forall(source => source == root || isBelow(source)))
    }

    /** The heap at `scope`, without what nothing keeps alive.
     *
     * The variables that go out of scope are dead. Removing the dead objects once leaves none, as nothing a live object points to is
     * dead.
     *
     * The elements whose index depends on a variable gone out of scope are dangling: each must be forgettable, what it holds being
     * reached through it or the other dangling elements only (see `isClosed`), and all go together, with what only they kept alive.
     */
    def prune(scope: Int)(using Symbols): HeapPointApproximation = {
      def withoutDead(heap: HeapPointApproximation): HeapPointApproximation =
        heap.withoutObject(heap.deadObjects)

      def isForgettable(heap: HeapPointApproximation, element: HeapElement, dangling: Set[HeapElement]): Boolean =
        heap.isClosed(heap.resolveObjectGraph(element), dangling - element)

      def danglingIndex(heap: HeapPointApproximation, element: HeapElement, outOfScope: Set[Identifier]): DanglingIndex = {
        val variables = exprOps.variablesOf(element.index).map(_.id).filter(outOfScope).toSeq
        val holders = try {
          heap.resolveDependencyGraph(heap.resolveObjectGraph(element)).dependencies.filter(_.target == element).toSeq
        } catch {
          case _: HeapError => Seq.empty
        }

        DanglingIndex(element, variables, holders)
      }

      def withoutDangling(heap: HeapPointApproximation, outOfScope: Set[Identifier]): HeapPointApproximation = {
        val dangling = heap.objects.keySet.collect { case element: HeapElement if element.hasDependencyOn(outOfScope) => element }

        if (dangling.isEmpty) {
          return heap
        }

        dangling.toSeq
          .filter(element => !isForgettable(heap, element, dangling))
          .map(element => danglingIndex(heap, element, outOfScope))
          .sortBy(_.getMessage)
          .headOption
          .foreach(error => throw error)

        withoutDead(heap.withoutObject(dangling))
      }

      val scoped = withScope(scope)
      val outOfScope = scoped.deadObjects.collect { case HeapVariable(identifier) => identifier }

      withoutDangling(withoutDead(scoped), outOfScope)
    }

    /** Replaces objects as given by `substitution`, merging those that become equal. */
    def renamed(substitution: Map[HeapObject, HeapObject]): HeapPointApproximation = {
      val newObjects = objects.foldLeft(OrderedMap.empty[HeapObject, HeapScopedObject]) { case (objects, (heapObject, scoped)) =>
        val key = heapObject.substitute(substitution)

        objects.updatedWith(key) {
          case Some(existing) => Some(existing.copy(scope = existing.scope.min(scoped.scope)))
          case None => Some(HeapScopedObject(scoped.scope, key))
        }
      }

      val newResults = results.map { case (site, location) => site -> location.substitute(substitution) }

      copy(objects = newObjects, references = references.substitute(substitution), results = newResults)
    }

    /** Moves `heapObjects` under `registry`, all at once. */
    def withRelocate(registry: ExpressionRegistry, heapObjects: Iterable[HeapObject]): HeapPointApproximation =
      renamed(heapObjects.map(heapObject => heapObject -> heapObject.relocate(registry)).toOrderedMap)

    /** Translates indices and conditions through `substitution`, from a callee's parameters to the arguments of its call. */
    def withSubstitution(substitution: Map[ValDef, Expr]): HeapPointApproximation = {
      val parameters = substitution.keySet.map(_.id)
      val indexed = objects.keySet.collect {
        case slot: HeapElement if slot.hasDependencyOn(parameters) => slot
      }

      val reindexed = indexed.foldLeft(this) { (heap, slot) =>
        val reindexedSlot = HeapElement(slot.owner, ElementAccessor(exprOps.replaceFromSymbols(substitution, slot.index)))

        heap.renamed(OrderedMap((slot: HeapObject) -> (reindexedSlot: HeapObject)))
      }

      reindexed.copy(references = reindexed.references.map(_.withSubstitution(substitution)))
    }

    /** Forgets the conditions that mention one of `identifiers`. */
    def withoutConditionOn(identifiers: Set[Identifier]): HeapPointApproximation =
      copy(references = references.map(_.withoutConditionOn(identifiers)))

    /** The values and the locations of expressions that did not exist in `before`. */
    def created(before: HeapPointApproximation): Set[HeapObject] =
      objects.keySet.collect {
        case value @ (_: HeapInstance | _: HeapTuple | _: HeapCollection) if !before.contains(value) => value
        case location: HeapValueLocation if !before.contains(location) => location
      }

    /** The elements of mutable type that hold something else than in `before`, apart from those that only registered their original. */
    def resolveReplacedElements(before: HeapPointApproximation)(using symbols: Symbols): Seq[HeapElement] = {
      def holdsOriginal(element: HeapElement): Boolean =
        resolveValues(element).forall {
          case original: HeapOriginalValue => original.slot == element
          case _ => false
        }

      objects.keySet.toSeq.collect {
        case element: HeapElement if symbols.isMutableType(element.tpe) && before.references.get(element) != references.get(element) && !holdsOriginal(element) =>
          element
      }
    }

    /** Imports the slots `other` assigned, the locations it created and the originals it registered. */
    def withOverride(other: HeapPointApproximation): HeapPointApproximation = {
      val sources = other.references.sources.filter {
        case _: HeapSlot => true
        case location: HeapValueLocation => !contains(location)
        case location: HeapOriginalLocation => !contains(location)
        case _ => false
      }
      val imported = copy(objects = (other.objects -- other.variables) ++ objects)

      sources.foldLeft(imported)((heap, source) => heap.withReference(source, other.references(source)))
    }

    /** The union of both heaps, joined at `expr`: objects, references and results. */
    def merge(expr: Expr, other: HeapPointApproximation)(using Symbols): HeapPointApproximation = {
      if (isEmpty) {
        return other
      }

      if (other.isEmpty) {
        return this
      }

      val merged = copy(
        objects = other.objects ++ objects,
        references = withForeignReferences(other).references.union(other.withForeignReferences(this).references),
        results = results ++ other.results
      )

      merged.withOriginalTargets(ExpressionID(expr))
    }

    /** Adopts the references `other` has for objects this heap does not know. */
    private def withForeignReferences(other: HeapPointApproximation): HeapPointApproximation = {
      val adopted = other.references.sources.foldLeft(references) {
        case (result, slot: HeapSlot) if !contains(slot.owner) && result.get(slot).isEmpty => result.updated(slot, other.references(slot))
        case (result, value: HeapValue) if !contains(value) => result.updated(value, other.references(value))
        case (result, location: HeapOriginalLocation) if !contains(location) => result.updated(location, other.references(location))
        case (result, _) => result
      }

      copy(references = adopted)
    }

    /** Joins at `expr` the heaps of the two branches of an `if` on `condition`: registries and results are merged, references that
     * differ become conditional on `condition`.
     */
    def mergeWithCondition(expr: Expr, condition: Expr, elze: HeapPointApproximation)(using Symbols): HeapPointApproximation = {
      if (isEmpty) {
        return elze
      }

      if (elze.isEmpty) {
        return this
      }

      val registeredHeap = exprOps
        .variablesOf(condition)
        .foldLeft(copy(objects = elze.objects ++ objects))((heap, variable) => heap.withObject(HeapVariable(variable.id)))

      val merged = registeredHeap.copy(
        references = withForeignReferences(elze).references.conditional(condition, elze.withForeignReferences(this).references),
        results = results ++ elze.results
      )

      merged.withOriginalTargets(ExpressionID(expr))
    }

    /** `reference` with every location replaced by what it points to, except the opaque locations. */
    def dereference(reference: HeapReference): HeapReference = {
      def dereferenceFrom(reference: HeapReference, visited: Set[HeapLocation]): HeapReference = reference match {
        case ExactHeapReference(_: HeapOpaqueLocation) =>
          reference

        case ExactHeapReference(location: HeapLocation) if visited(location) =>
          NoHeapReference

        case ExactHeapReference(location: HeapLocation) =>
          dereferenceFrom(references(location), visited + location)

        case AmbiguousHeapReference(targets) =>
          targets.foldLeft(NoHeapReference: HeapReference)((result, target) => result.union(dereferenceFrom(ExactHeapReference(target), visited)))

        case ConditionalHeapReference(condition, thenn, elze) =>
          HeapReference.conditional(condition, dereferenceFrom(thenn, visited), dereferenceFrom(elze, visited))

        case _ =>
          reference
      }

      dereferenceFrom(reference, OrderedSet.empty)
    }

    /** The part of this heap that `root` reaches: the registered objects reached from it through references and slots, and their references. */
    def resolveObjectGraph(root: HeapObject): HeapObjectGraph = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ references(node).toSet ++ children(node), reached + node)
      }

      val objects = reach(List(root), OrderedSet.empty).filter(node => node == root || contains(node))
      val treeReferences = objects.foldLeft(HeapReferences.empty) { (result, source) =>
        references.get(source).fold(result)(result.updated(source, _))
      }

      HeapObjectGraph(root, objects, treeReferences)
    }

    /** The part of this heap above `graph`: the paths from the variables to each of its objects. */
    def resolveDependencyGraph(graph: HeapObjectGraph): HeapObjectDependencyGraph =
      new HeapObjectDependencyGraph(this, graph)

    /** The paths from the variables to what `source` points to and to each value inside it, under the conditions both hold. Throws as
     * `HeapObjectDependencyGraph.dependencies` does.
     */
    def resolvePathsTo(source: HeapObject): Seq[HeapTargetDependency] = {
      val graph = resolveObjectGraph(source)

      resolveDependencyGraph(graph).dependenciesOn(graph.targets)
    }

    /** Whether `slot` holds its original, first registered at `site`: whether `site` is the first read of a slot nothing assigned. */
    def isFirstReadAt(slot: HeapSlot, site: ExpressionID): Boolean =
      resolveValues(slot).exists {
        case original: HeapOriginalValue => original.slot == slot && original.site == site
        case _ => false
      }

    /** Whether every variable path reaching what `source` points to goes through `source`, none of it being hidden behind an opaque location. */
    def isFresh(source: HeapObject): Boolean = {
      if (resolveObjectGraph(source).isOpaque) {
        return false
      }

      try {
        resolvePathsTo(source).forall(_.isReachable(source))
      } catch {
        case _: HeapError => false
      }
    }
  }

  object HeapPointApproximation {
    /** The union of `heaps`, joined at `expr`, or the empty heap at `scope` when there are none. */
    def merge(expr: Expr, scope: Int, heaps: Seq[HeapPointApproximation])(using Symbols): HeapPointApproximation =
      heaps.reduceOption(_.merge(expr, _)).getOrElse(empty(scope))

    /** The heap with nothing registered, at `scope`. */
    def empty(scope: Int): HeapPointApproximation = HeapPointApproximation(scope, OrderedMap.empty, HeapReferences.empty, OrderedMap.empty)

    /** The heap at the entry of a function: each mutable parameter points to a location holding its own original value. */
    def initial(scope: Int, params: Seq[ValDef])(using symbols: Symbols): HeapPointApproximation = {
      def declareParameter(heap: HeapPointApproximation, vd: ValDef): HeapPointApproximation = {
        if (!symbols.isMutableType(vd.tpe)) {
          return heap.withDeclareVariable(vd.id, NoHeapReference)
        }

        val site = ExpressionID(vd.toVariable)
        val location = HeapValueLocation(site)
        val (value, registered) = heap.withValue(site, vd.tpe)

        registered
          .withLocation(location)
          .withReference(location, ExactHeapReference(value))
          .withDeclareVariable(vd.id, ExactHeapReference(location))
      }

      params.foldLeft(empty(scope))(declareParameter)
    }
  }
}
