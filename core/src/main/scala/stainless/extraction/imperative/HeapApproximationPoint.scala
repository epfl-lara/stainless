/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec
import scala.reflect.ClassTag

trait HeapApproximationPoints extends HeapApproximations {
  import s._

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

    /** Every object kept alive by the variables in scope and the pending expression results. */
    private lazy val liveObjects: Set[HeapObject] = {
      def reachFrom(visited: Set[HeapObject], heapObject: HeapObject): Set[HeapObject] = {
        if (visited(heapObject)) {
          return visited
        }

        (references(heapObject).toSet ++ children(heapObject)).foldLeft(visited + heapObject)(reachFrom)
      }

      val roots = variables.filter(variable => objects(variable).scope <= scope) ++ results.values

      roots.foldLeft(OrderedSet.empty[HeapObject])(reachFrom)
    }

    /** The objects nothing keeps alive anymore, variables out of scope included. */
    private lazy val deadObjects: Set[HeapObject] = objects.keySet -- liveObjects

    /** Whether nothing is registered. */
    def isEmpty: Boolean = objects.isEmpty

    /** Whether `heapObject` is registered. */
    def isAlive(heapObject: HeapObject): Boolean = objects.contains(heapObject)

    /** The registered variables. */
    def variables: Set[HeapVariable] =
      objects.keySet.collect { case variable: HeapVariable => variable }

    /** The values `holder` resolves to, all of kind `T`. */
    def resolveValues[T <: HeapValue](holder: HeapObject)(using tag: ClassTag[T]): Set[T] =
      references.resolve(holder).collect {
        case value: T => value
        case value: HeapValue => throw new IllegalStateException(s"$value is not a ${tag.runtimeClass.getSimpleName}")
      }

    /** The slots of `value` that the heap knows about: its fields, tuple components or elements. */
    def resolveSlots(value: HeapValue): Seq[HeapSlot] =
      children(value).toSeq
        .flatMap {
          case elements: HeapElements => children(elements).toSeq
          case child => Seq(child)
        }
        .collect { case slot: HeapSlot => slot }

    /** Registers `heapObject` at the current scope. */
    private def withObject(heapObject: HeapObject): HeapPointApproximation = {
      if (isAlive(heapObject)) {
        return this
      }

      copy(objects = objects + (heapObject -> HeapScopedObject(scope, heapObject)))
    }

    /** Registers the instance created at `site`. */
    def withInstance(site: ExpressionID): (HeapInstance, HeapPointApproximation) = {
      val instance = HeapInstance(site)

      (instance, withObject(instance))
    }

    /** Registers the tuple created at `site`. */
    def withTuple(site: ExpressionID): (HeapTuple, HeapPointApproximation) = {
      val tuple = HeapTuple(site)

      (tuple, withObject(tuple))
    }

    /** Registers the collection created by `e`. */
    def withCollection(e: Expr): (HeapCollection, HeapPointApproximation) =
      withCollection(ExpressionID(e))

    /** Registers the collection created at `site`, with its own element set. */
    def withCollection(site: ExpressionID): (HeapCollection, HeapPointApproximation) = {
      val collection = HeapCollection(site)
      val registeredHeap = withObject(collection).withObject(collection.elements)

      (collection, registeredHeap.withReference(collection, ExactHeapReference(collection.elements)))
    }

    /** Registers the location of the immutable value written at `site`: it holds no object, but is distinct for each write. */
    def withImmutable(site: ExpressionID): (HeapLocation, HeapPointApproximation) = {
      val location = HeapValueLocation(site)

      (location, withLocation(location))
    }

    /** Registers the value created at `site`, of the kind given by `tpe`. */
    def withValue(site: ExpressionID, tpe: Type)(using Symbols): (HeapValue, HeapPointApproximation) = {
      val value = HeapValue(site, tpe)

      (value, withValue(value))
    }

    /** Registers `value`, unless it is a collection already alive. */
    def withValue(value: HeapValue): HeapPointApproximation = value match {
      case instance: HeapInstance => withInstance(instance.site)._2
      case tuple: HeapTuple => withTuple(tuple.site)._2
      case collection: HeapCollection if isAlive(collection) => this
      case collection: HeapCollection => withCollection(collection.site)._2
    }

    /** Registers `slot`, unless it already is: its owner must be registered. */
    def withSlot(slot: HeapSlot): HeapPointApproximation = {
      if (!isAlive(slot.parent)) {
        throw new IllegalStateException(s"the owner of $slot is not registered")
      }

      withObject(slot)
    }

    /** Registers `original`, unless it already is: the owner of its slot must be registered. */
    def withOriginal(original: HeapOriginalLocation): HeapPointApproximation = {
      if (!isAlive(original.slot.parent)) {
        throw new IllegalStateException(s"the owner of ${original.slot} is not registered")
      }

      withObject(original)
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

    /** Keeps the variables in `identifiers`, and the other variables and pending results connected to their objects, all at the current scope. */
    def withRestriction(identifiers: Set[Identifier]): HeapPointApproximation = {
      @tailrec
      def connect(kept: Set[HeapObject], shared: Set[HeapValue], others: Set[HeapObject]): (Set[HeapObject], Set[HeapObject]) = {
        val (aliases, outside) = others.partition(other => resolveTargetTree(other).targets.values.exists(shared))

        if (aliases.isEmpty) {
          return (kept, outside)
        }

        connect(kept ++ aliases, shared ++ aliases.flatMap(resolveTargetTree(_).targets.values), outside)
      }

      val (parameters, others) = variables.partition(variable => identifiers(variable.identifier))
      val candidates: Set[HeapObject] = others ++ results.values
      val (kept, outside) = connect(parameters.toOrderedSet, parameters.flatMap(resolveTargetTree(_).targets.values), candidates)
      val rescoped = kept
        .collect { case variable: HeapVariable => variable }
        .foldLeft(objects)((objects, variable) => objects.updated(variable, HeapScopedObject(scope, variable)))
      val keptResults = results.filter { case (_, location) => kept(location) }

      copy(objects = rescoped, results = keptResults)
        .withoutObject(outside.collect { case variable: HeapVariable => variable })
        .prune(scope)
    }

    /** Makes the variables `identifiers` point to nothing, keeping them declared. */
    def withoutReferencesOf(identifiers: Set[Identifier]): HeapPointApproximation =
      identifiers.foldLeft(this)((heap, identifier) => heap.withReference(HeapVariable(identifier), NoHeapReference))

    /** Makes `source`, which is registered, point to `reference`. */
    def withReference(source: HeapObject, reference: HeapReference): HeapPointApproximation = {
      if (!isAlive(source)) {
        throw new IllegalStateException(s"$source is updated but not registered")
      }

      copy(references = references.updated(source, reference))
    }

    /** Makes an element of `head` point to `reference`. */
    def withAssignElement(head: HeapCollection, index: Expr, reference: HeapReference): HeapPointApproximation = {
      val slot = head.resolveSlot(ElementAccessor(index))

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

    /** The location of the result recorded at `site`. */
    def resolveResult(site: ExpressionID): HeapReference =
      results
        .get(site)
        .fold(NoHeapReference: HeapReference)(ExactHeapReference(_))

    /** Forgets the results recorded at `sites`. */
    def withoutResults(sites: Set[ExpressionID]): HeapPointApproximation =
      copy(results = results -- sites)

    /** Forgets the results recorded for `e` and its subexpressions. */
    def withoutResults(e: Expr): HeapPointApproximation = {
      val removed = exprOps.collect[ExpressionID](inner => OrderedSet(ExpressionID(inner)))(e)

      copy(results = results -- removed)
    }

    /** The same heap, at `scope`. */
    def withScope(scope: Int): HeapPointApproximation =
      copy(scope = scope)

    /** The heap in canonical form: collections that no longer share their elements get back a single element set, and locations, then values, only reachable through one holder that does not tell them apart become one location, then one value. */
    private def normalize: HeapPointApproximation = {
      def normalizeCollection(heap: HeapPointApproximation, head: HeapCollection): HeapPointApproximation = {
        val own = heap.resolveSlots(head).map(_.accessor).toOrderedSet
        val others = (heap.references(head).toSet - head.elements).collect { case elements: HeapElements => elements }
        val (overridden, moved) = others
          .flatMap(elements => heap.resolveSlots(elements.owner))
          .collect { case slot: HeapElement => slot }
          .partition(slot => own(slot.accessor))

        val renaming: Map[HeapObject, HeapObject] =
          moved.map(slot => (slot: HeapObject) -> (head.resolveSlot(slot.accessor): HeapObject)).toOrderedMap ++
          others.map(elements => (elements: HeapObject) -> (head.elements: HeapObject))

        val merged = heap
          .withoutObject(overridden)
          .renamed(renaming)

        moved.map(slot => head.resolveSlot(slot.accessor)).foldLeft(merged) { (heap, slot) =>
          heap.withReference(slot, heap.references(slot).union(ExactHeapReference(HeapOriginalLocation(slot))))
        }
      }

      val unshared = objects.keySet
        .collect { case head: HeapCollection => head }
        .filter { head =>
          val elements = references(head).toSet

          elements.size > 1 && elements.forall(references.parentsOf(_) == OrderedSet(head))
        }

      def isClosed(heap: HeapPointApproximation, holder: HeapObject, values: Set[HeapValue]): Boolean = {
        val region: Set[HeapValue] = heap.resolveTargetTree(holder).targets.values

        def isInside(parent: HeapObject, visited: Set[HeapObject]): Boolean = parent match {
          case _ if visited(parent) => true
          case slot: HeapSlot => region(slot.owner)
          case HeapOriginalLocation(slot) => region(slot.owner)
          case collection: HeapCollection => region(collection)
          case location: HeapValueLocation => !heap.results.valuesIterator.contains(location) && heap.references.parentsOf(location).forall(isInside(_, visited + location))
          case _ => false
        }

        val inner: Set[HeapObject] = (region -- values) ++ region.collect { case collection: HeapCollection => collection.elements }

        inner.forall(node => heap.references.parentsOf(node).forall(isInside(_, OrderedSet.empty)))
      }

      def mergeTargets(heap: HeapPointApproximation, holder: HeapObject): HeapPointApproximation = {
        val targets = heap.references(holder) match {
          case AmbiguousHeapReference(references) => references
          case _ => OrderedSet.empty[HeapObject]
        }
        val values = targets.collect { case value: HeapValue => value }

        if (values.size < 2 || values.size != targets.size) {
          return heap
        }

        if (!values.forall(value => heap.references.parentsOf(value) == OrderedSet(holder))) {
          return heap
        }

        if (!isClosed(heap, holder, values)) {
          return heap
        }

        val kept = values.minBy(value => (!value.isOriginal, value.site.expr.getPos.line, value.site.expr.getPos.col, value.site.toString))
        val unassigned = values
          .flatMap(heap.resolveSlots)
          .map(_.accessor)
          .filter(accessor => values.exists(value => heap.references.get(HeapSlot(value, accessor)).isEmpty))
        val merged = heap.renamed((values - kept).map(value => (value: HeapObject) -> (kept: HeapObject)).toOrderedMap)

        unassigned.foldLeft(merged) { (heap, accessor) =>
          val slot = HeapSlot(kept, accessor)

          heap.withSlot(slot).withReference(slot, heap.references(slot).union(ExactHeapReference(HeapOriginalLocation(slot))))
        }
      }

      def mergeLocations(heap: HeapPointApproximation, holder: HeapObject): HeapPointApproximation = {
        val targets = heap.references(holder) match {
          case AmbiguousHeapReference(references) => references
          case _ => OrderedSet.empty[HeapObject]
        }
        val locations: Set[HeapLocation] = targets.collect {
          case location: HeapValueLocation => location
          case original: HeapOriginalLocation if original.slot == holder && heap.isAlive(original) => original
        }

        if (locations.size < 2 || locations.size != targets.size) {
          return heap
        }

        if (!locations.forall(location => heap.references.parentsOf(location) == OrderedSet(holder) && !heap.results.valuesIterator.contains(location))) {
          return heap
        }

        val held: Set[HeapObject] = locations.toOrderedSet
        val contents = locations.flatMap(location => heap.references(location).toSet)
        val values = contents.collect { case value: HeapValue => value }
        lazy val isMergeable = values.size == contents.size && values.forall(value => heap.references.parentsOf(value).subsetOf(held)) && isClosed(heap, holder, values)

        if (locations.exists(_.isInstanceOf[HeapOriginalLocation]) && !isMergeable) {
          return heap
        }

        val kept = locations
          .collectFirst { case original: HeapOriginalLocation => original }
          .getOrElse(locations.collect { case location: HeapValueLocation => location }.minBy(location => (location.site.expr.getPos.line, location.site.expr.getPos.col, location.site.toString)))

        heap.renamed((locations - kept).map(location => (location: HeapObject) -> (kept: HeapObject)).toOrderedMap)
      }

      val normalized = unshared.foldLeft(this)(normalizeCollection)
      val merged = normalized.references.sources.foldLeft(normalized)(mergeLocations)

      merged.references.sources.foldLeft(merged)(mergeTargets)
    }

    /** The heap at `scope`, without what nothing keeps alive; elements whose index goes out of scope are dropped when nothing else sees them. */
    def prune(scope: Int): HeapPointApproximation = {
      @tailrec
      def pruneFixpoint(heap: HeapPointApproximation): HeapPointApproximation = {
        val normalized = heap.normalize
        val pruned = normalized.withoutObject(normalized.deadObjects)

        if (pruned == heap) {
          return pruned
        }

        pruneFixpoint(pruned)
      }

      def pruneDanglingObject(heap: HeapPointApproximation, outOfScope: Set[Identifier]): HeapPointApproximation = {
        def isPrunable(slot: HeapElement): Boolean = {
          val roots = heap.variables ++ heap.results.values
          val targets = heap.resolveTargetTree(slot).targets.values
          val withoutSlot = heap.withoutObject(Seq(slot))
          val visible = roots.flatMap(withoutSlot.resolveTargetTree(_).targets.values)

          if (targets.exists(visible)) {
            return false
          }

          val elements = heap.resolveSlots(slot.owner)
          val withoutElements = heap.withoutObject(elements)
          val outside = roots.flatMap(withoutElements.resolveTargetTree(_).targets.values)

          if (elements.forall(element => !heap.resolveTargetTree(element).targets.values.exists(outside))) {
            return true
          }

          targets.forall(target => !target.isOriginal || HeapAccessor.fromExpression(target.site.expr)._2.contains(slot.accessor))
        }

        if (outOfScope.isEmpty) {
          return heap
        }

        val dangling = heap.objects.keySet.collect {
          case slot: HeapElement if slot.hasDependencyOn(outOfScope) => slot
        }

        if (dangling.isEmpty) {
          return heap
        }

        dangling
          .find(slot => !isPrunable(slot))
          .foreach(slot => throw AliasingRewriteException.danglingIndex(slot.index))

        val withoutDangling = heap.withoutObject(dangling)

        pruneFixpoint(withoutDangling.withoutObject(withoutDangling.deadObjects))
      }

      val scoped = withScope(scope)
      val outOfScope = scoped.deadObjects.collect { case HeapVariable(identifier) => identifier }
      val pruned = pruneFixpoint(scoped.withoutObject(scoped.deadObjects))

      pruneDanglingObject(pruned, outOfScope)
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
        val reindexedSlot = slot.owner.resolveSlot(ElementAccessor(exprOps.replaceFromSymbols(substitution, slot.index)))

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
        case value: HeapValue if !before.isAlive(value) => value
        case location: HeapValueLocation if !before.isAlive(location) => location
      }

    /** Imports the slots `other` assigned, the originals it named and the locations it created, translating its unread originals into what this heap held. */
    def withOverride(other: HeapPointApproximation): HeapPointApproximation = {
      def translated(reference: HeapReference): HeapReference = reference.flatMap {
        case HeapOriginalLocation(slot) => references(slot)
        case target => ExactHeapReference(target)
      }

      val slots = other.references.sources.collect { case slot: HeapSlot => slot }
      val sources = other.references.sources.collect {
        case original: HeapOriginalLocation => original
        case location: HeapValueLocation if !isAlive(location) => location
      }
      val imported = copy(objects = (other.objects -- other.variables) ++ objects)
      val withSlots = slots.foldLeft(imported)((heap, slot) => heap.withReference(slot, translated(other.references(slot))))

      sources.foldLeft(withSlots)((heap, source) => heap.withReference(source, translated(other.references(source))))
    }

    /** The union of both heaps: objects, references and results. */
    def merge(other: HeapPointApproximation): HeapPointApproximation = {
      if (isEmpty) {
        return other
      }

      if (other.isEmpty) {
        return this
      }

      copy(
        objects = other.objects ++ objects,
        references = withForeignReferences(other).references.union(other.withForeignReferences(this).references),
        results = results ++ other.results
      )
    }

    /** Adopts the references `other` has for objects this heap does not know. */
    private def withForeignReferences(other: HeapPointApproximation): HeapPointApproximation = {
      val adopted = other.references.sources.foldLeft(references) {
        case (result, slot: HeapSlot) if !isAlive(slot.owner) && result.get(slot).isEmpty => result.updated(slot, other.references(slot))
        case (result, value: HeapValue) if !isAlive(value) => result.updated(value, other.references(value))
        case (result, original: HeapOriginalLocation) if !isAlive(original) => result.updated(original, other.references(original))
        case (result, _) => result
      }

      copy(references = adopted)
    }

    /** Joins the heaps of the two branches of an `if` on `condition`: registries and results are merged, references that differ become conditional on `condition`. */
    def mergeWithCondition(condition: Expr, elze: HeapPointApproximation): HeapPointApproximation = {
      if (isEmpty) {
        return elze
      }

      if (elze.isEmpty) {
        return this
      }

      val registeredHeap = exprOps
        .variablesOf(condition)
        .foldLeft(copy(objects = elze.objects ++ objects))((heap, variable) => heap.withObject(HeapVariable(variable.id)))

      registeredHeap.copy(
        references = withForeignReferences(elze).references.conditional(condition, elze.withForeignReferences(this).references),
        results = results ++ elze.results
      )
    }

    /** `reference` with every location replaced by what it points to, except the originals not read yet and the opaque locations. */
    def dereference(reference: HeapReference): HeapReference = {
      def dereferenceFrom(reference: HeapReference, visited: Set[HeapLocation]): HeapReference = reference match {
        case ExactHeapReference(original: HeapOriginalLocation) if !isAlive(original) =>
          reference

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

    /** The variables holding the object of `location`, each with the conditions under which it does.
     *
     * A variable holds it when, under some conditions, it reaches through exactly one location at each step a location that `location` also reaches so.
     */
    def resolveSharing(location: HeapLocation): Map[Identifier, Set[HeapTargetCondition]] = {
      def exactLocations(reference: HeapReference, conditions: Set[HeapTargetCondition], visited: Set[HeapLocation]): Seq[(HeapLocation, Set[HeapTargetCondition])] = reference match {
        case ExactHeapReference(designated: HeapLocation) if !visited(designated) =>
          (designated -> conditions) +: exactLocations(references(designated), conditions, visited + designated)

        case ConditionalHeapReference(condition, thenn, elze) =>
          exactLocations(thenn, HeapTargetCondition.and(conditions, OrderedSet(HeapTargetCondition(Seq(condition -> true)))), visited) ++
            exactLocations(elze, HeapTargetCondition.and(conditions, OrderedSet(HeapTargetCondition(Seq(condition -> false)))), visited)

        case _ =>
          Seq.empty
      }

      val shared = exactLocations(ExactHeapReference(location), OrderedSet(HeapTargetCondition.always), OrderedSet.empty)

      variables.toSeq
        .map { variable =>
          val held = exactLocations(references(variable), OrderedSet(HeapTargetCondition.always), OrderedSet.empty)
          val conditions = for {
            (heldLocation, heldConditions) <- held
            (sharedLocation, sharedConditions) <- shared
            if heldLocation == sharedLocation
            condition <- HeapTargetCondition.and(heldConditions, sharedConditions)
          } yield condition

          variable.identifier -> conditions.toOrderedSet
        }
        .filter { case (_, conditions) => conditions.nonEmpty }
        .toOrderedMap
    }

    /** The part of this heap that `root` reaches: the registered objects reached from it through references and slots, and their references. */
    def resolveTargetTree(root: HeapObject): HeapTargetTree = {
      @tailrec
      def reach(pending: List[HeapObject], reached: Set[HeapObject]): Set[HeapObject] = pending match {
        case Nil => reached
        case node :: rest if reached(node) => reach(rest, reached)
        case node :: rest => reach(rest ++ references(node).toSet ++ children(node), reached + node)
      }

      val objects = reach(List(root), OrderedSet.empty).filter(node => node == root || isAlive(node))
      val treeReferences = objects.foldLeft(HeapReferences.empty) { (result, source) =>
        references.get(source).fold(result)(result.updated(source, _))
      }

      HeapTargetTree(root, objects, treeReferences)
    }

    /** The variable paths that reach `targets`, with the targets met at each step; none when an opaque location reaches one of them,
     * as the paths through it cannot be listed.
     */
    def resolveDependencies(targets: HeapTargetSet): Option[HeapTargetDependencySet] = {
      if (targets.values.exists(references.isReachedOpaquely)) {
        return None
      }

      def dependenciesOf(target: HeapTarget, visiting: Set[HeapValue]): Set[HeapTargetDependency] =
        references.holdersOf(target.value).flatMap { holder =>
          val holderTargets = dereference(references(holder)).toTargets
          val condition = holderTargets.conditionsOf(target)

          holder match {
            case _ if condition.isEmpty => OrderedSet.empty
            case HeapVariable(identifier) => OrderedSet(HeapTargetDependency(condition, identifier, Seq.empty, Seq(holderTargets)))
            case slot: HeapSlot if !visiting(slot.owner) =>
              dependenciesOf(HeapTarget(condition, slot.owner), visiting + target.value).map(_.appended(slot.accessor, holderTargets))
            case _ => OrderedSet.empty
          }
        }

      Some(targets.targets.flatMap(dependenciesOf(_, OrderedSet.empty)))
    }

    /** Whether every variable path reaching what `source` points to goes through `source`, none of it being hidden behind an opaque location. */
    def isFresh(source: HeapObject): Boolean = {
      val tree = resolveTargetTree(source)

      !tree.isOpaque && resolveDependencies(tree.targets).exists(_.forall(_.isReachable(source)))
    }
  }

  object HeapPointApproximation {
    /** The union of `heaps`, or the empty heap at `scope` when there are none. */
    def merge(scope: Int, heaps: Seq[HeapPointApproximation]): HeapPointApproximation =
      heaps.reduceOption(_.merge(_)).getOrElse(empty(scope))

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
