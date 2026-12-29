/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import scala.annotation.tailrec
import scala.collection.immutable.SortedSet

trait HeapApproximations extends CallResults { self: HeapApproximationPoints =>
  val s: Trees
  import s._

  /** Identifies one expression instance, by reference rather than by structure, within a call context. */
  final class ExpressionID(val registry: ExpressionRegistry, val expr: Expr) {
    /** Two ids are equal when they refer to the same expression instance in the same registry. */
    override def equals(other: Any): Boolean = other match {
      case that: ExpressionID => (expr.asInstanceOf[AnyRef] eq that.expr.asInstanceOf[AnyRef]) && registry == that.registry
      case _ => false
    }

    /** Consistent with `equals`: the expression is hashed by identity. */
    override def hashCode: Int = 31 * System.identityHashCode(expr) + registry.hashCode

    /** The loop iterations and calls this site comes from, the closest first. */
    def contexts: List[ExpressionID] =
      registry.context.toList.flatMap(context => context :: context.contexts)

    /** Whether this site, as a context, moves a site one iteration of a loop back rather than into a call. */
    def isIteration: Boolean = expr.isInstanceOf[While]

    /** The start of the expression and its position, as a user reads them. */
    def asString: String = expr.getPos match {
      case inox.utils.NoPosition => s"`${expr.asShortString(40)}`"
      case position => s"`${expr.asShortString(40)}` at ${position.line}:${position.col}"
    }

    /** Short form for debugging: the start of the expression, its position and its call context. */
    override def toString: String = s"<${expr.toString.linesIterator.next().take(10)}${registry.context.fold("")(callsite => s" in $callsite")}@${expr.getPos.line}:${expr.getPos.col}>"
  }

  object ExpressionID {
    /** The id of `expr` in the analysed function itself, outside of any call. */
    def apply(expr: Expr): ExpressionID = ExpressionRegistry.root.resolve(expr)
  }

  /** The call context in which expressions are identified: none for the analysed function, a call for the expressions of an inlined callee. */
  final case class ExpressionRegistry private (context: Option[ExpressionID]) {
    /** The registry of the expressions seen through the call `context`. */
    def withContext(context: ExpressionID): ExpressionRegistry = ExpressionRegistry(Some(context))

    /** The id of `expr` in this registry. */
    def resolve(expr: Expr): ExpressionID = new ExpressionID(this, expr)

    /** Moves `id`, together with the chain of calls it comes from, under this registry. */
    def relocate(id: ExpressionID): ExpressionID =
      id.registry.context
        .fold(this)(context => withContext(relocate(context)))
        .resolve(id.expr)

    /** The id that `relocate` moved to `id`, when `id` is under this registry. */
    def unrelocate(id: ExpressionID): Option[ExpressionID] = {
      if (id.registry == this) {
        return Some(ExpressionRegistry.root.resolve(id.expr))
      }

      id.registry.context
        .flatMap(unrelocate)
        .map(context => ExpressionRegistry(context).resolve(id.expr))
    }
  }

  object ExpressionRegistry {
    /** The registry of the analysed function itself. */
    val root: ExpressionRegistry = ExpressionRegistry(None)

    /** The registry of the expressions coming from the call `context`. */
    def apply(context: ExpressionID): ExpressionRegistry = root.withContext(context)
  }

  /** A node of the heap: a variable, a value, one of its slots, an element set or a location. */
  /** Caches the structural hash of an immutable case class, which holds types and expressions that are costly to hash again.
   * The heap analysis keys its maps and sets by these objects.
   */
  sealed trait CachedHash extends Product {
    private var cachedHash: Int = 0

    override def hashCode: Int = {
      if (cachedHash == 0) cachedHash = scala.util.hashing.MurmurHash3.caseClassHash(this)
      cachedHash
    }
  }

  sealed abstract class HeapObject extends CachedHash {
    /** Whether this object is an opaque location. */
    def isOpaque: Boolean = this.isInstanceOf[HeapOpaqueLocation]

    /** Whether this object is a location, where an object is held. */
    def isLocation: Boolean = this.isInstanceOf[HeapLocation]

    /** Whether this object is a value. */
    def isValue: Boolean = this.isInstanceOf[HeapValue]

    /** This object as a user reads it. */
    def asString: String

    /** Replaces the objects matched by `substitution`; a slot, an element set or the original of a slot follows its owner when the
     * owner is replaced.
     */
    def substitute(substitution: PartialFunction[HeapObject, HeapObject]): HeapObject = {
      def owner(value: HeapValue): HeapValue = value.substitute(substitution) match {
        case substituted: HeapValue => substituted
        case other => throw new IllegalArgumentException(s"Substitution maps owner $value of $this to non-value $other")
      }

      def slot(slot: HeapSlot): HeapSlot = slot.substitute(substitution) match {
        case substituted: HeapSlot => substituted
        case other => throw new IllegalArgumentException(s"Substitution maps slot $slot of $this to non-slot $other")
      }

      if (substitution.isDefinedAt(this)) {
        return substitution(this)
      }

      this match {
        case HeapInstanceField(instance, accessor) => HeapInstanceField(owner(instance), accessor)
        case HeapTupleField(tuple, accessor) => HeapTupleField(owner(tuple), accessor)
        case HeapElement(collection, accessor) => HeapElement(owner(collection), accessor)
        case HeapElements(collection) => owner(collection).elements
        case original @ HeapOriginalValue(originalSlot) => HeapOriginalValue(slot(originalSlot))(original.site)
        case HeapOriginalLocation(original) => HeapOriginalLocation(slot(original))
        case other => other
      }
    }

    /** Moves this object under `registry`; only the locations of expressions and the values they created have a site to move. */
    def relocate(registry: ExpressionRegistry): HeapObject = this match {
      case HeapValueLocation(site) => HeapValueLocation(registry.relocate(site))
      case HeapInstance(site, tpe) => HeapInstance(registry.relocate(site), tpe)
      case HeapTuple(site, tpe) => HeapTuple(registry.relocate(site), tpe)
      case HeapCollection(site, tpe) => HeapCollection(registry.relocate(site), tpe)

      case other => throw new IllegalArgumentException(s"$other is not a site")
    }
  }

  /** A variable or a slot: what holds an object. */
  sealed trait HeapHolder extends HeapObject {
    /** Replaces the objects matched by `substitution`, which maps a holder to a holder. */
    override def substitute(substitution: PartialFunction[HeapObject, HeapObject]): HeapHolder = super.substitute(substitution) match {
      case holder: HeapHolder => holder

      case other => throw new IllegalArgumentException(s"Substitution maps holder $this to non-holder $other")
    }
  }

  /** A program variable. */
  case class HeapVariable(identifier: Identifier) extends HeapHolder {
    def asString: String = s"`${identifier.name}`"
  }

  /** An object of the program: one an expression produced, or what a slot held before anything assigned it. */
  sealed abstract class HeapValue extends HeapObject {
    /** The elements of this value when it is a collection, a node that collections sharing their elements point to. */
    def elements: HeapElements = HeapElements(this)

    private def className(tpe: Type): String = tpe match {
      case ct: ClassType => ct.id.name
      case _: ArrayType => "Array"
      case _: MutableMapType => "MutableMap"
      case tuple: TupleType => s"Tuple${tuple.bases.size}"
      case other => other.toString
    }

    private def asBuiltString(site: ExpressionID, tpe: Type): String = {
      val contexts = site.contexts
      val calls = contexts.filterNot(_.isIteration).map(call => s", in the call ${call.asString}")
      val iterations = contexts.count(_.isIteration)
      val back = if (iterations == 0) "" else s", $iterations loop iteration${if (iterations == 1) "" else "s"} back"

      site.expr match {
        case Variable(identifier, _, _) if contexts.isEmpty => s"the ${className(tpe)} passed as `${identifier.name}`"
        case _ => s"the ${className(tpe)} built by ${site.asString}${calls.mkString}$back"
      }
    }

    /** This value as a user reads it: a parameter by its name, a value an expression built by that expression and the calls and
     * loop iterations it comes from, an original by the slot that held it.
     */
    def asString: String = this match {
      case HeapInstance(site, tpe) => asBuiltString(site, tpe)
      case HeapTuple(site, tpe) => asBuiltString(site, tpe)
      case HeapCollection(site, tpe) => asBuiltString(site, tpe)
      case HeapOriginalValue(slot) => s"what ${slot.asSelectionString} held initially"
    }

    /** The type of this value as far as the heap knows: a common supertype when it stands for values of different types, the type
     * its slot declares for the original of a slot.
     */
    def resolveType(using Symbols): Type = this match {
      case HeapInstance(_, tpe) => tpe
      case HeapTuple(_, tpe) => tpe
      case HeapCollection(_, tpe) => tpe
      case HeapOriginalValue(slot) => slot.tpe
    }

    /** Whether this value may be of type `target`, as far as its type tells: unless both are classes that no class derives from,
     * such as two traits that a case class extends both.
     */
    def canBe(target: Type)(using symbols: Symbols): Boolean = (resolveType.getType, target.getType) match {
      case (own: ClassType, other: ClassType) =>
        val ownCd = symbols.getClass(own.id)
        (ownCd +: ownCd.descendants).exists(cd => cd.id == other.id || cd.ancestors.exists(_.id == other.id))
      case _ => true
    }
  }

  object HeapValue {
    /** The value produced at `site`, of the kind given by its type. */
    def apply(site: ExpressionID, tpe: Type)(using Symbols): HeapValue = tpe.getType match {
      case _: TupleType => HeapTuple(site, tpe)
      case _: ArrayType | _: MutableMapType => HeapCollection(site, tpe)
      case _ => HeapInstance(site, tpe)
    }
  }

  /** A place inside a value that holds a reference: a field, a tuple component or a collection element. */
  sealed abstract class HeapSlot extends HeapHolder {
    /** The value this slot belongs to. */
    def owner: HeapValue

    /** How this slot is reached from its owner. */
    def accessor: HeapAccessor

    /** The object this slot is registered under: its owner, or the element set for a collection element. */
    def parent: HeapObject

    /** The type of what this slot may hold, as declared by the type of its owner; untyped when the owner's type does not tell. */
    def tpe(using Symbols): Type

    /** What this slot is in its owner: a field, a component or an element. */
    def kind: String = this match {
      case _: HeapInstanceField => "field"
      case _: HeapTupleField => "component"
      case _: HeapElement => "element"
    }

    /** The name of this slot in its owner: the field name, the component number, or the index or key. */
    def label: String = this match {
      case HeapInstanceField(_, FieldAccessor(identifier)) => identifier.name
      case HeapTupleField(_, TupleAccessor(index)) => s"_$index"
      case HeapElement(_, ElementAccessor(index)) => index.asShortString(20)
    }

    def asString: String = s"the $kind `$label` of ${owner.asString}"

    /** This slot as a selection from the first owner that is not an original, followed by that owner. */
    def asSelectionString: String = {
      def selection(slot: HeapSlot): (String, HeapValue) = slot.owner match {
        case HeapOriginalValue(inner) =>
          val (path, base) = selection(inner)
          (slot.accessor.asString(path), base)

        case owner =>
          (slot.accessor.asString(""), owner)
      }

      val (path, base) = selection(this)

      s"`${path.stripPrefix(".")}` of ${base.asString}"
    }
  }

  object HeapSlot {
    /** The slot of `owner` reached through `accessor`, whose kinds match by construction; an original has any kind. */
    def apply(owner: HeapValue, accessor: HeapAccessor): HeapSlot = (owner, accessor) match {
      case (_: HeapInstance | _: HeapOriginalValue, accessor: FieldAccessor) => HeapInstanceField(owner, accessor)
      case (_: HeapTuple | _: HeapOriginalValue, accessor: TupleAccessor) => HeapTupleField(owner, accessor)
      case (_: HeapCollection | _: HeapOriginalValue, accessor: ElementAccessor) => HeapElement(owner, accessor)

      case _ => throw new IllegalArgumentException(s"$accessor is not a component of $owner")
    }
  }

  /** An instance of a class. */
  case class HeapInstance(site: ExpressionID, tpe: Type) extends HeapValue

  /** A tuple. */
  case class HeapTuple(site: ExpressionID, tpe: Type) extends HeapValue

  /** An array or a mutable map. */
  case class HeapCollection(site: ExpressionID, tpe: Type) extends HeapValue

  /** What `slot` held before anything assigned it: an instance, a tuple or a collection, as the type of the slot tells. A slot has a
   * single original, equal whatever its `site`: where it was first seen, the read of the slot or the join where the slot was
   * assigned on some paths only, which only keys its folding in loops.
   */
  case class HeapOriginalValue(slot: HeapSlot)(val site: ExpressionID) extends HeapValue

  /** A field of an instance. */
  case class HeapInstanceField(owner: HeapValue, accessor: FieldAccessor) extends HeapSlot {
    def parent: HeapObject = owner

    /** The type of the field in the class of the owner, or in one of its descendants when the owner's type is a supertype. */
    def tpe(using Symbols): Type = owner.resolveType.getType match {
      case ct: ClassType =>
        ct.getField(accessor.identifier)
          .orElse(ct.tcd.descendants.view.flatMap(_.fields.find(_.id == accessor.identifier)).headOption)
          .fold(Untyped: Type)(_.tpe)
      case _ => Untyped
    }
  }

  /** A component of a tuple. */
  case class HeapTupleField(owner: HeapValue, accessor: TupleAccessor) extends HeapSlot {
    def parent: HeapObject = owner

    def tpe(using Symbols): Type = owner.resolveType.getType match {
      case TupleType(bases) if bases.isDefinedAt(accessor.index - 1) => bases(accessor.index - 1)
      case _ => Untyped
    }
  }

  /** The elements of a collection, kept apart so that several collections can share them. */
  case class HeapElements(owner: HeapValue) extends HeapObject {
    def asString: String = s"the elements of ${owner.asString}"
  }

  /** The element of a collection at a given index or key. */
  case class HeapElement(owner: HeapValue, accessor: ElementAccessor) extends HeapSlot {
    def parent: HeapObject = owner.elements

    def tpe(using Symbols): Type = owner.resolveType.getType match {
      case ArrayType(base) => base
      case MutableMapType(_, to) => to
      case _ => Untyped
    }

    /** The index or key of this element. */
    def index: Expr = accessor.index

    /** Whether the index of this element mentions one of `identifiers`. */
    def hasDependencyOn(identifiers: Set[Identifier]): Boolean = exprOps.variablesOf(index).exists(variable => identifiers(variable.id))
  }

  /** Where an object is held: it stands for exactly one object, possibly unknown among what it points to, except an opaque location.
   *
   * The variables and slots pointing to the same location hold the same object.
   */
  sealed trait HeapLocation extends HeapObject {
    /** Replaces the objects matched by `substitution`, which maps a location to a location. */
    override def substitute(substitution: PartialFunction[HeapObject, HeapObject]): HeapLocation = super.substitute(substitution) match {
      case location: HeapLocation => location

      case other => throw new IllegalArgumentException(s"Substitution maps location $this to non-location $other")
    }
  }

  /** Where the result of an expression is stored. */
  case class HeapValueLocation(site: ExpressionID) extends HeapLocation {
    def asString: String = s"the result of ${site.asString}"
  }

  /** Where `slot` holds its original, which the slot points to by default. It holds nothing until registered with the original. */
  case class HeapOriginalLocation(slot: HeapSlot) extends HeapLocation {
    def asString: String = s"what ${slot.asSelectionString} held initially"
  }

  /** The objects that earlier iterations of a loop created at a site, or the originals a loop walked through, first seen at a site,
   * which the analysis no longer tells apart, or any object reachable from them.
   */
  case class HeapOpaqueLocation(site: ExpressionID) extends HeapLocation {
    def asString: String = s"the objects met at ${site.asString} in several iterations of a loop, which the analysis no longer tells apart"
  }

  /** An object registered in the heap, with the scope it was declared in. */
  case class HeapScopedObject(scope: Int, value: HeapObject)

  /** What an object points to: nothing, one object, one of several objects, or a choice depending on a condition. */
  sealed abstract class HeapReference extends CachedHash {
    /** Points to the targets of both references. */
    def union(other: HeapReference): HeapReference

    /** Replaces each target by the one `f` gives for it, keeping the conditions. */
    def map(f: HeapObject => HeapObject): HeapReference =
      flatMap(target => ExactHeapReference(f(target)))

    /** Replaces each target by the reference `f` gives for it, keeping the conditions. */
    def flatMap(f: HeapObject => HeapReference): HeapReference = this match {
      case ConditionalHeapReference(condition, thenn, elze) => HeapReference.conditional(condition, thenn.flatMap(f), elze.flatMap(f))
      case other => HeapReference.union(other.toSet.map(f))
    }

    /** Forgets the conditions that mention one of `identifiers`, keeping the targets of both branches. */
    def withoutConditionOn(identifiers: Set[Identifier]): HeapReference = this match {
      case ConditionalHeapReference(condition, thenn, elze) if exprOps.variablesOf(condition).exists(variable => identifiers(variable.id)) =>
        thenn.withoutConditionOn(identifiers).union(elze.withoutConditionOn(identifiers))

      case ConditionalHeapReference(condition, thenn, elze) =>
        HeapReference.conditional(condition, thenn.withoutConditionOn(identifiers), elze.withoutConditionOn(identifiers))

      case other => other
    }

    /** Replaces the variables of `substitution` in every condition. */
    def withSubstitution(substitution: Map[ValDef, Expr]): HeapReference = this match {
      case ConditionalHeapReference(condition, thenn, elze) =>
        HeapReference.conditional(exprOps.replaceFromSymbols(substitution, condition), thenn.withSubstitution(substitution), elze.withSubstitution(substitution))

      case other => other
    }

    /** All the targets, whatever the conditions. */
    def toSet: Set[HeapObject]

    /** The values this reference points to, each with the conditions under which it does. */
    def toTargets: HeapTargetSet = this match {
      case ConditionalHeapReference(condition, thenn, elze) =>
        val thenTargets = thenn.toTargets.restrict(OrderedSet(HeapTargetCondition(Seq(condition -> true))))
        val elzeTargets = elze.toTargets.restrict(OrderedSet(HeapTargetCondition(Seq(condition -> false))))

        HeapTargetSet.from(thenTargets.targets ++ elzeTargets.targets)

      case other =>
        HeapTargetSet.from(other.toSet.collect { case value: HeapValue => HeapTarget(OrderedSet(HeapTargetCondition.always), value) })
    }

    /** Whether this reference, dereferenced beforehand, may point to several values under one of its conditions. */
    def isAmbiguous: Boolean = this match {
      case NoHeapReference => false
      case ExactHeapReference(_: HeapValue) => false
      case ConditionalHeapReference(_, thenn, elze) => thenn.isAmbiguous || elze.isAmbiguous
      case _ => true
    }

    /** Whether this reference may designate an opaque location. */
    def isOpaque: Boolean = toSet.exists(_.isOpaque)

    /** The value this reference, dereferenced beforehand, points to under `condition`, when it can point to no other. */
    def knownValue(condition: HeapTargetCondition): Option[HeapValue] = {
      val values = toTargets.restrict(OrderedSet(condition)).values

      Option.when(!isOpaque && values.size == 1)(values.head)
    }
  }

  object HeapReference {
    /** Points to the targets of all `references`. */
    def union(references: Iterable[HeapReference]): HeapReference =
      references.foldLeft(NoHeapReference: HeapReference)(_.union(_))

    /** `thenn` when `condition` holds and `elze` otherwise, simplified: nested choices on the same condition are resolved and identical branches merged. */
    def conditional(condition: Expr, thenn: HeapReference, elze: HeapReference): HeapReference = {
      def assume(reference: HeapReference, holds: Boolean): HeapReference = reference match {
        case ConditionalHeapReference(`condition`, thenThenn, elseElze) =>
          assume(if (holds) thenThenn else elseElze, holds)

        case ConditionalHeapReference(other, otherThenn, otherElze) =>
          val assumedThenn = assume(otherThenn, holds)
          val assumedElze = assume(otherElze, holds)

          if (assumedThenn == assumedElze) assumedThenn else ConditionalHeapReference(other, assumedThenn, assumedElze)

        case other =>
          other
      }

      condition match {
        case Not(inner) => return conditional(inner, elze, thenn)
        case _ =>
      }

      val simplifiedThenn = assume(thenn, true)
      val simplifiedElze = assume(elze, false)

      if (simplifiedThenn == simplifiedElze) simplifiedThenn else ConditionalHeapReference(condition, simplifiedThenn, simplifiedElze)
    }
  }

  /** Points to nothing. */
  case object NoHeapReference extends HeapReference {
    def union(other: HeapReference): HeapReference = other

    def toSet: Set[HeapObject] = OrderedSet.empty
  }

  /** Points to exactly one object. */
  case class ExactHeapReference(reference: HeapObject) extends HeapReference {
    def union(other: HeapReference): HeapReference = other match {
      case NoHeapReference => this
      case ExactHeapReference(r) if r == reference => this
      case ExactHeapReference(r) => AmbiguousHeapReference(OrderedSet(reference, r))
      case AmbiguousHeapReference(rs) => AmbiguousHeapReference(rs + reference)
      case conditional: ConditionalHeapReference => conditional.union(this)
    }

    def toSet: Set[HeapObject] = OrderedSet(reference)
  }

  /** Points to one of several objects, without knowing which. */
  case class AmbiguousHeapReference(references: Set[HeapObject]) extends HeapReference {
    def union(other: HeapReference): HeapReference = other match {
      case NoHeapReference => this
      case ExactHeapReference(r) => AmbiguousHeapReference(references + r)
      case AmbiguousHeapReference(rs) => AmbiguousHeapReference(references ++ rs)
      case conditional: ConditionalHeapReference => conditional.union(this)
    }

    def toSet: Set[HeapObject] = references
  }

  /** Points to the targets of `thenn` when `condition` holds, and to those of `elze` otherwise. */
  case class ConditionalHeapReference(condition: Expr, thenn: HeapReference, elze: HeapReference) extends HeapReference {
    def union(other: HeapReference): HeapReference = other match {
      case ConditionalHeapReference(`condition`, otherThenn, otherElze) =>
        HeapReference.conditional(condition, thenn.union(otherThenn), elze.union(otherElze))

      case _ =>
        HeapReference.conditional(condition, thenn.union(other), elze.union(other))
    }

    def toSet: Set[HeapObject] = thenn.toSet ++ elze.toSet
  }

  /** The references of all objects, with the reverse index from each target to the objects pointing to it.
   *
   * An object that was never assigned, or was assigned its default, points to its original location for a slot, and to nothing
   * otherwise.
   * Variables and slots point only to locations.
   */
  case class HeapReferences private (
    private val references: Map[HeapObject, HeapReference],
    private val parents: Map[HeapObject, Set[HeapObject]]
  ) {
    /** What `source` points to; a slot that was never assigned points to its original location. */
    def apply(source: HeapObject): HeapReference =
      get(source).getOrElse(default(source))

    /** What `source` was explicitly assigned, if anything. */
    def get(source: HeapObject): Option[HeapReference] =
      references.get(source)

    /** The objects explicitly assigned something. */
    def sources: Set[HeapObject] = references.keySet

    /** The objects pointing directly to `target`. */
    def parentsOf(target: HeapObject): Set[HeapObject] = parents.getOrElse(target, OrderedSet.empty)

    /** The objects pointing directly to `target`, and its slot for an original location while the slot points to it by default. */
    def sourcesOf(target: HeapObject): Set[HeapObject] = target match {
      case HeapOriginalLocation(slot) if get(slot).isEmpty => parentsOf(target) + slot
      case _ => parentsOf(target)
    }

    /** Makes `source` point to `reference`; a variable or a slot can only point to locations. */
    def updated(source: HeapObject, reference: HeapReference): HeapReferences = {
      val targets = reference.toSet

      if (source.isInstanceOf[HeapHolder] && !targets.forall(_.isLocation)) {
        throw new IllegalArgumentException(s"$source can only point to locations")
      }

      val previous = get(source).fold(OrderedSet.empty[HeapObject])(_.toSet)

      if (reference == default(source)) {
        return HeapReferences(references - source, reindexed(source, previous, OrderedSet.empty))
      }

      HeapReferences(references + (source -> reference), reindexed(source, previous, targets))
    }

    private def reindexed(source: HeapObject, previous: Set[HeapObject], targets: Set[HeapObject]): Map[HeapObject, Set[HeapObject]] = {
      val withoutPrevious = previous.foldLeft(parents) { (parents, target) =>
        parents.updatedWith(target)(_.map(_ - source).filter(_.nonEmpty))
      }

      targets.foldLeft(withoutPrevious) { (parents, target) =>
        parents.updatedWith(target)(sources => Some(sources.getOrElse(OrderedSet.empty) + source))
      }
    }

    private def default(source: HeapObject): HeapReference = source match {
      case slot: HeapSlot => ExactHeapReference(HeapOriginalLocation(slot))
      case _ => NoHeapReference
    }

    /** The objects `source` ends up at, following references until a value, an opaque location or an object pointing to nothing. */
    def resolve(source: HeapObject): Set[HeapObject] = {
      def resolveFrom(source: HeapObject, visited: Set[HeapObject]): Set[HeapObject] = {
        if (visited(source)) {
          return OrderedSet.empty
        }

        val targets = apply(source).toSet

        if (source.isValue || source.isOpaque || targets.isEmpty) {
          return OrderedSet(source)
        }

        targets.flatMap(resolveFrom(_, visited + source))
      }

      resolveFrom(source, OrderedSet.empty)
    }

    /** Points each object to the targets it has in either map. */
    def union(other: HeapReferences): HeapReferences =
      combine(other)(_.union(_))

    /** Points each object to what it has in this map when `condition` holds, and in `elze` otherwise. */
    def conditional(condition: Expr, elze: HeapReferences): HeapReferences =
      combine(elze)(HeapReference.conditional(condition, _, _))

    private def combine(other: HeapReferences)(f: (HeapReference, HeapReference) => HeapReference): HeapReferences =
      (references.keySet ++ other.references.keySet).foldLeft(this) { (result, source) =>
        result.updated(source, f(apply(source), other(source)))
      }

    /** Rewrites every reference with `f`. */
    def map(f: HeapReference => HeapReference): HeapReferences =
      references.foldLeft(HeapReferences.empty) { case (result, (source, reference)) =>
        result.updated(source, f(reference))
      }

    /** Replaces objects as given by `substitution`, joining the references of the objects that become equal. */
    def substitute(substitution: PartialFunction[HeapObject, HeapObject]): HeapReferences =
      references.foldLeft(HeapReferences.empty) { case (result, (source, reference)) =>
        val key = source.substitute(substitution)
        val substituted = reference.map(_.substitute(substitution))

        result.updated(key, result.get(key).fold(substituted)(_.union(substituted)))
      }

    /** Drops the references of the objects in `pruned`, and the references to them. */
    def prune(pruned: Set[HeapObject]): HeapReferences = {
      val withoutSources = pruned.foldLeft(this)((result, source) => result.updated(source, default(source)))
      val holders = pruned.flatMap(withoutSources.parentsOf) -- pruned

      holders.foldLeft(withoutSources) { (result, holder) =>
        result.updated(holder, result(holder).flatMap(target => if (pruned(target)) NoHeapReference else ExactHeapReference(target)))
      }
    }
  }

  object HeapReferences {
    /** No references at all. */
    val empty: HeapReferences = HeapReferences(OrderedMap.empty, OrderedMap.empty)
  }

  /** A conjunction of choices, each a condition with the value it must have. */
  case class HeapTargetCondition(choices: Seq[(Expr, Boolean)]) extends CachedHash {
    /** Whether both conjunctions require some condition to have opposite values, so that they never hold together. */
    def isDisjoint(other: HeapTargetCondition): Boolean =
      choices.exists { case (condition, holds) => other.choices.contains(condition -> !holds) }

    /** Whether this conjunction implies `other`: it requires all the choices `other` does. */
    def implies(other: HeapTargetCondition): Boolean =
      other.choices.forall(choices.contains)

    /** Both conjunctions at once. */
    def and(other: HeapTargetCondition): HeapTargetCondition =
      HeapTargetCondition((choices ++ other.choices).distinct)
  }

  object HeapTargetCondition {
    /** The empty conjunction, which always holds. */
    val always: HeapTargetCondition = HeapTargetCondition(Seq.empty)

    /** The disjunction of `conditions` as an expression, positioned at `tree`. */
    def toExpression(conditions: Set[HeapTargetCondition], tree: Expr): Expr = {
      if (conditions.exists(_.choices.isEmpty)) {
        return BooleanLiteral(true).copiedFrom(tree)
      }

      val disjuncts = conditions.toSeq.map { condition =>
        andJoin(condition.choices.map { case (choice, holds) => if (holds) choice else Not(choice).copiedFrom(tree) })
      }

      orJoin(disjuncts)
    }

    /** The conjunctions of one condition from `first` and one from `second` that can hold together. */
    def and(first: Set[HeapTargetCondition], second: Set[HeapTargetCondition]): Set[HeapTargetCondition] =
      for {
        firstCondition <- first
        secondCondition <- second
        if !firstCondition.isDisjoint(secondCondition)
      } yield firstCondition.and(secondCondition)
  }

  /** A value pointed to, with the conditions under which it is. */
  case class HeapTarget(conditions: Set[HeapTargetCondition], value: HeapValue) extends CachedHash {
    /** The same value, under other conditions. */
    def withConditions(conditions: Set[HeapTargetCondition]): HeapTarget = copy(conditions = conditions)
  }

  /** The values something may point to, each with its conditions. */
  case class HeapTargetSet(targets: Set[HeapTarget]) {
    /** The values, whatever the conditions. */
    def values: Set[HeapValue] = targets.map(_.value)

    /** Whether no value can be pointed to. */
    def isEmpty: Boolean = targets.isEmpty

    /** The conditions under which `value` is pointed to. */
    def conditionsOf(value: HeapValue): Set[HeapTargetCondition] =
      targets
        .find(_.value == value)
        .fold(OrderedSet.empty[HeapTargetCondition])(_.conditions)

    /** The conditions under which this set points to `target`, compatible with those of `target`. */
    def conditionsOf(target: HeapTarget): Set[HeapTargetCondition] =
      restrict(target.conditions).conditionsOf(target.value)

    /** Whether no two values can be pointed to at the same time. */
    def isDisjoint: Boolean =
      targets.forall(first => targets.forall(second => first == second || first.conditions.forall(condition => second.conditions.forall(condition.isDisjoint))))

    /** The values found in both sets, under the conditions where both point to them. */
    def intersect(other: HeapTargetSet): HeapTargetSet = {
      val intersected = targets
        .map(target => target.withConditions(HeapTargetCondition.and(target.conditions, other.conditionsOf(target.value))))
        .filter(_.conditions.nonEmpty)

      HeapTargetSet(intersected)
    }

    /** The targets satisfying `predicate`. */
    def filter(predicate: HeapTarget => Boolean): HeapTargetSet =
      HeapTargetSet(targets.filter(predicate))

    /** For each value, the targets `f` gives for it, under the conditions of both. */
    def flatMap(f: HeapValue => HeapTargetSet): HeapTargetSet =
      HeapTargetSet.from(targets.flatMap(target => f(target.value).restrict(target.conditions).targets))

    /** The targets that can still be pointed to once `conditions` are also required. */
    def restrict(conditions: Set[HeapTargetCondition]): HeapTargetSet = {
      val restricted = targets
        .map(target => target.withConditions(HeapTargetCondition.and(conditions, target.conditions)))
        .filter(_.conditions.nonEmpty)

      HeapTargetSet(restricted)
    }
  }

  object HeapTargetSet {
    /** `value`, pointed to unconditionally. */
    def of(value: HeapValue): HeapTargetSet = HeapTargetSet(OrderedSet(HeapTarget(OrderedSet(HeapTargetCondition.always), value)))

    /** Groups `targets` by value, merging their conditions. */
    def from(targets: Iterable[HeapTarget]): HeapTargetSet = {
      val grouped = targets
        .orderedGroupBy(_.value)
        .map { case (value, group) => HeapTarget(group.flatMap(_.conditions).toOrderedSet, value) }
        .toOrderedSet

      HeapTargetSet(grouped)
    }
  }

  /** One step from a value to one of its slots. */
  sealed abstract class HeapAccessor {
    /** The selection of this step from `path`, as written in the source. */
    def asString(path: String): String = this match {
      case FieldAccessor(identifier) => s"$path.${identifier.name}"
      case TupleAccessor(index) => s"$path._$index"
      case ElementAccessor(index) => s"$path(${index.asShortString(20)})"
    }
  }

  /** A class field. */
  case class FieldAccessor(identifier: Identifier) extends HeapAccessor

  /** A tuple component, counted from 1. */
  case class TupleAccessor(index: Int) extends HeapAccessor

  /** A collection element, at an index or key. */
  case class ElementAccessor(index: Expr) extends HeapAccessor

  object HeapAccessor {
    /** The selection of `accessors` from `root`, as written in the source. */
    def asString(root: Identifier, accessors: Seq[HeapAccessor]): String =
      s"`${accessors.foldLeft(root.name)((path, accessor) => accessor.asString(path))}`"

    /** Splits a selection such as `a.f(i)._1` into its base and the steps leading from it, skipping casts and annotations. */
    def fromExpression(e: Expr): (Expr, Seq[HeapAccessor]) = e match {
      case ClassSelector(owner, field) => appended(owner, FieldAccessor(field))
      case TupleSelect(owner, index) => appended(owner, TupleAccessor(index))
      case ArraySelect(owner, index) => appended(owner, ElementAccessor(index))
      case MutableMapApply(owner, key) => appended(owner, ElementAccessor(key))
      case AsInstanceOf(owner, _) => fromExpression(owner)
      case Annotated(owner, _) => fromExpression(owner)
      case _ => (e, Seq.empty)
    }

    /** Rebuilds the selection of `accessors` from `base`. */
    def toExpression(base: Expr, accessors: Seq[HeapAccessor])(using Symbols): Expr = accessors.foldLeft(base) {
      case (owner, FieldAccessor(field)) => select(owner, field)
      case (owner, TupleAccessor(index)) => TupleSelect(owner, index).copiedFrom(owner)
      case (owner, ElementAccessor(index)) => owner.getType.getType match {
        case _: ArrayType => ArraySelect(owner, index).copiedFrom(owner)
        case _: MutableMapType => MutableMapApply(owner, index).copiedFrom(owner)
        case _ => throw UnrebuildableValueException(owner)
      }
    }

    /** Selects `field` on `receiver`, casting it to the class that declares the field when needed. */
    def select(receiver: Expr, field: Identifier)(using Symbols): Expr =
      ClassSelector(narrow(receiver, field)._1, field).copiedFrom(receiver)

    /** Casts `receiver` to the class that declares `field`, and returns that class type. */
    def narrow(receiver: Expr, field: Identifier)(using symbols: Symbols): (Expr, ClassType) = receiver.getType.getType match {
      case receiverType: ClassType =>
        val fieldClass = symbols.classForField(receiverType, field).getOrElse(throw UnknownFieldOwnerException(receiver))
        val fieldClassType = fieldClass.toType

        (castTo(receiver, fieldClassType), fieldClassType)

      case _ =>
        throw UnrebuildableValueException(receiver)
    }

    /** Casts `value` to `tpe`, unless it already has that type. */
    def castTo(value: Expr, tpe: Type)(using symbols: Symbols): Expr =
      if (symbols.isSubtypeOf(value.getType, tpe)) value
      else Annotated(AsInstanceOf(value, tpe).copiedFrom(value), Seq(DropVCs)).copiedFrom(value)

    /** `base` with the part reached through `accessors` replaced by `value`, rebuilding every value along the way. */
    def updated(base: Expr, accessors: Seq[HeapAccessor], value: Expr)(using Symbols): Expr = {
      def updatedClass(receiver: Expr, field: Identifier, value: Expr): Expr = {
        val (narrowedReceiver, fieldClassType) = narrow(receiver, field)
        val rebuiltReceiver = ClassConstructor(fieldClassType, fieldClassType.tcd.fields.map { vd =>
          if (vd.id == field) castTo(value, vd.tpe)
          else ClassSelector(narrowedReceiver, vd.id).copiedFrom(receiver)
        }).copiedFrom(value)

        castTo(rebuiltReceiver, receiver.getType)
      }

      def updatedTuple(receiver: Expr, index: Int, value: Expr): Expr = receiver.getType.getType match {
        case TupleType(bases) =>
          Tuple(bases.indices.map { position =>
            if (position + 1 == index) castTo(value, bases(position))
            else TupleSelect(receiver, position + 1).copiedFrom(receiver)
          }).copiedFrom(value)

        case _ =>
          throw UnrebuildableValueException(receiver)
      }

      accessors match {
        case Seq() => castTo(value, base.getType)
        case FieldAccessor(field) +: rest => updatedClass(base, field, updated(select(base, field), rest, value))
        case TupleAccessor(index) +: rest => updatedTuple(base, index, updated(TupleSelect(base, index).copiedFrom(base), rest, value))
        case ElementAccessor(index) +: rest => base.getType.getType match {
          case _: ArrayType => ArrayUpdated(base, index, updated(ArraySelect(base, index).copiedFrom(base), rest, value)).copiedFrom(base)
          case _: MutableMapType => MutableMapUpdated(base, index, updated(MutableMapApply(base, index).copiedFrom(base), rest, value)).copiedFrom(base)
          case _ => throw UnrebuildableValueException(base)
        }
      }
    }

    /** The base and steps of `owner`, followed by `accessor`. */
    private def appended(owner: Expr, accessor: HeapAccessor): (Expr, Seq[HeapAccessor]) = {
      val (base, accessors) = fromExpression(owner)

      (base, accessors :+ accessor)
    }
  }
}
