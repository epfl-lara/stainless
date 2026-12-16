/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package oo

import inox.collections.*


import scala.reflect._
import scala.collection.mutable.{Map => MutableMap}

// Note: we can't extend `ast.Definitions` here as termination.Trees
// extends the bounds on `type Symbols`...
trait Definitions extends innerfuns.Trees { self: Trees =>

  class ClassDef(
    val id: Identifier,
    val tparams: Seq[TypeParameterDef],
    val parents: Seq[ClassType], // Set of direct parents
    val fields: Seq[ValDef],
    val flags: Seq[Flag]
  ) extends Definition {

    def isAbstract: Boolean = flags.contains(IsAbstract)
    def isSealed: Boolean = flags.contains(IsSealed)

    def ancestors(using s: Symbols): Seq[TypedClassDef] = {
      val allAncestors = parents.flatMap(_.lookupClass).flatMap(tcd => tcd +: tcd.ancestors)
      val typedMap = allAncestors.orderedGroupBy(_.cd).map { case (cd, tcds) =>
        val tps = cd.typeArgs.zipWithIndex.map { case (tp, i) =>
          val insts @ (head +: tail) = tcds.map(_.tps(i)): @unchecked
          if (tp.isCovariant) s.greatestLowerBound(insts)
          else if (tp.isContravariant) s.leastUpperBound(insts)
          else if (tail.forall(_ == head)) head
          else Untyped
        }

        cd -> cd.typed(tps)
      }
      allAncestors.map(_.cd).distinct.map(typedMap)
    }

    /** The linearization of this class, in which Scala looks for the implementation of its members:
      * for `C extends P1 with ... with Pn`, `C` followed by the linearizations of `Pn`, ..., `P1`,
      * where only the last occurrence of each class is kept. */
    def linearization(using s: Symbols): Seq[ClassDef] =
      this +: parents.flatMap(ct => s.lookupClass(ct.id)).foldLeft(Seq.empty[ClassDef]) { (acc, p) =>
        val l = p.linearization
        l.filterNot(c => acc.exists(_.id == c.id)) ++ acc
      }

    def children(using s: Symbols): Seq[ClassDef] = s.childrenOf(id)

    def descendants(using s: Symbols): Seq[ClassDef] = s.descendantsOf(id)

    def typeMembers(using s: Symbols): Seq[SymbolIdentifier] = s.typeMembersOf(id)

    def typeArgs = tparams map (_.tp)

    def typed(tps: Seq[Type])(using Symbols): TypedClassDef = TypedClassDef(this, tps)
    def typed(using Symbols): TypedClassDef = typed(typeArgs)

    def copy(
      id: Identifier = this.id,
      tparams: Seq[TypeParameterDef] = this.tparams,
      parents: Seq[ClassType] = this.parents,
      fields: Seq[ValDef] = this.fields,
      flags: Seq[Flag] = this.flags
    ): ClassDef = new ClassDef(id, tparams, parents, fields, flags).setPos(this)
  }

  case class TypedClassDef(cd: ClassDef, tps: Seq[Type])(using val symbols: Symbols) extends Tree {
    copiedFrom(cd)

    @inline def id: Identifier = cd.id

    @inline def tpSubst: Map[TypeParameter, Type] = _tpSubst.get
    private val _tpSubst = inox.utils.Lazy((cd.typeArgs zip tps).filter(p => p._1 != p._2).toOrderedMap)

    @inline def parents: Seq[TypedClassDef] = _parents.get
    private val _parents = inox.utils.Lazy(cd.parents.flatMap {
      tpe => typeOps.instantiateType(tpe, tpSubst).asInstanceOf[ClassType].lookupClass
    })

    @inline def ancestors: Seq[TypedClassDef] = _ancestors.get
    private val _ancestors = inox.utils.Lazy(cd.ancestors.map {
      tcd => tcd.cd.typed(tcd.tps.map(typeOps.instantiateType(_, tpSubst)))
    })

    @inline def children: Seq[TypedClassDef] = _children.get
    private val _children = inox.utils.Lazy(cd.children.flatMap { cd =>
      val pct = cd.parents.find(_.id == id).get
      symbols.unify(pct, ClassType(id, tps), cd.typeArgs ++ tps.flatMap(typeOps.typeParamsOf)).map { tpSubst =>
        val bound = tpSubst.map(_._1).toOrderedSet
        val fullSubst = tpSubst.toOrderedMap ++ cd.typeArgs.filterNot(bound).map(tp => tp -> tp.bounds)
        typeOps.instantiateType(ClassType(cd.id, cd.typeArgs), fullSubst).asInstanceOf[ClassType].tcd
      }
    })

    @inline def descendants: Seq[TypedClassDef] = _descendants.get
    private val _descendants = inox.utils.Lazy(children.flatMap(tcd => tcd +: tcd.descendants).distinct)

    @inline def fields: Seq[ValDef] = _fields.get
    private val _fields = inox.utils.Lazy({
      if (tpSubst.isEmpty) cd.fields
      else cd.fields.map(vd => vd.copy(tpe = typeOps.instantiateType(vd.tpe, tpSubst)))
    })

    @inline def typeMembers: Seq[TypeDef] = _typeMembers.get
    private val _typeMembers = inox.utils.Lazy({
      val tds = cd.typeMembers.map(symbols.typeDefs)
      if (tpSubst.isEmpty) tds
      else tds.map(td => td.copy(rhs = typeOps.instantiateType(td.rhs, tpSubst)))
    })

    @inline def toType = ClassType(id, tps).copiedFrom(this)
  }

  class TypeDef(
    val id: Identifier,
    val tparams: Seq[TypeParameterDef],
    val rhs: Type,
    val flags: Seq[Flag],
  ) extends Definition {
    val typeArgs = tparams map (_.tp)

    val isAbstract: Boolean = flags contains IsAbstract
    def isFinal: Boolean = flags contains Final

    def bounds: TypeBounds = rhs match {
      case tb: TypeBounds => 
        assert(isAbstract)
        tb

      case _ =>
        TypeBounds(rhs, rhs, Seq.empty)
    }

    def lowerBound: Type = bounds.lo
    def upperBound: Type = bounds.hi

    def typed(tps: Seq[Type])(using Symbols): AppliedTypeDef =
      AppliedTypeDef(this, tps)

    def typed(using Symbols): AppliedTypeDef =
      typed(tparams.map(_.tp))

    def copy(
      id: Identifier = id,
      tparams: Seq[TypeParameterDef] = tparams,
      rhs: Type = rhs,
      flags: Seq[Flag] = flags,
    ): TypeDef = new TypeDef(id, tparams, rhs, flags).copiedFrom(this)
  }

  case class AppliedTypeDef(td: TypeDef, tps: Seq[Type]) extends Tree {
    copiedFrom(td)

    def isAbstract: Boolean = td.isAbstract
    def isFinal: Boolean = td.isFinal

    def bounds(using Symbols): TypeBounds = {
      val tpSubst = td.tparams.map(_.tp) zip tps
      typeOps.instantiateType(td.bounds, tpSubst.toOrderedMap) match {
        case tb: TypeBounds => tb
        case _ => sys.error("cannot happen")
      }
    }

    def lowerBound(using Symbols): Type = bounds.lo
    def upperBound(using Symbols): Type = bounds.hi

    def resolve(using Symbols): Type = {
      require(!isAbstract)
      val tpSubst = td.tparams.map(_.tp) zip tps
      typeOps.instantiateType(td.rhs, tpSubst.toOrderedMap)
    }
  }

  case class ClassLookupException(id: Identifier) extends LookupException(id, "class")

  case class TypeDefLookupException(id: Identifier) extends LookupException(id, "type def")


  type Symbols >: Null <: OOAbstractSymbols

  trait OOAbstractSymbols
    extends InnerFunsAbstractSymbols
       with oo.DependencyGraph
       with oo.TypeOps
       with oo.SymbolOps { self0: Symbols =>

    // The only value that can be assigned to `trees`, but that has to be
    // done in a concrete class explicitly overriding `trees`
    // Otherwise, we can run into initialization issue.
    protected val trees: self.type
    // More or less the same here
    protected val symbols: this.type
    import symbols.given

    val classes: Map[Identifier, ClassDef]
    val typeDefs: Map[Identifier, TypeDef]

    // The children of each class, in the order of their identifiers, see `ClassDef.children`
    private lazy val childrenMap: Map[Identifier, Seq[ClassDef]] =
      classes.values.toSeq.sortBy(_.id)
        .flatMap(cd => cd.parents.map(_.id).distinct.map(_ -> cd))
        .orderedGroupMap(_._1)(_._2)

    private[oo] def childrenOf(id: Identifier): Seq[ClassDef] = childrenMap.getOrElse(id, Seq.empty)

    // The type members of each class, in the order of `typeDefs`, see `ClassDef.typeMembers`
    private lazy val typeMembersMap: Map[Identifier, Seq[SymbolIdentifier]] =
      typeDefs.values.toSeq
        .flatMap(td => td.flags.collect { case IsTypeMemberOf(id) => id -> td.id.asInstanceOf[SymbolIdentifier] })
        .orderedGroupMap(_._1)(_._2)

    private[oo] def typeMembersOf(id: Identifier): Seq[SymbolIdentifier] = typeMembersMap.getOrElse(id, Seq.empty)

    private val descendantsCache = ConcurrentLookupMap.empty[Identifier, Seq[ClassDef]]

    private[oo] def descendantsOf(id: Identifier): Seq[ClassDef] =
      descendantsCache.getOrElseUpdate(id, childrenOf(id).flatMap(cd => cd +: descendantsOf(cd.id)).distinct)

    // The frontend and the extraction caches ask for the dependencies of every function, which would
    // otherwise recompute a transitive closure each time
    private val dependenciesCache = ConcurrentLookupMap.empty[Identifier, Set[Identifier]]

    override def dependencies(from: Identifier): Set[Identifier] =
      dependenciesCache.getOrElseUpdate(from, super.dependencies(from))

    private val typedClassCache = ConcurrentLookupMap.empty[(Identifier, Seq[Type]), Option[TypedClassDef]]
    def lookupClass(id: Identifier): Option[ClassDef] = classes.get(id)
    def lookupClass(id: Identifier, tps: Seq[Type]): Option[TypedClassDef] = {
      typedClassCache.getOrElse(id -> tps, {
        val res = lookupClass(id).map(_.typed(tps))
        typedClassCache(id -> tps) = res
        res
      })
    }

    def getClass(id: Identifier): ClassDef =
      lookupClass(id).getOrElse(throw ClassLookupException(id))
    def getClass(id: Identifier, tps: Seq[Type]): TypedClassDef =
      lookupClass(id, tps).getOrElse(throw ClassLookupException(id))

    private val appliedTypeDefCache = ConcurrentLookupMap.empty[(Identifier, Seq[Type]), Option[AppliedTypeDef]]

    def lookupTypeDef(id: Identifier): Option[TypeDef] = typeDefs.get(id)
    def lookupTypeDef(id: Identifier, tps: Seq[Type]): Option[AppliedTypeDef] = {
      appliedTypeDefCache.getOrElse(id -> tps, {
        val res = lookupTypeDef(id).map(_.typed(tps))
        appliedTypeDefCache(id -> tps) = res
        res
      })
    }

    def getTypeDef(id: Identifier): TypeDef =
      lookupTypeDef(id).getOrElse(throw TypeDefLookupException(id))
    def getTypeDef(id: Identifier, tps: Seq[Type]): AppliedTypeDef =
      lookupTypeDef(id, tps).getOrElse(throw TypeDefLookupException(id))

    def withoutLibrary: Symbols = {
      def isLibrary(defn: Definition): Boolean =
        defn.flags exists (_.name == "library")

      NoSymbols
        .withClasses(classes.values.filterNot(isLibrary).toSeq)
        .withFunctions(functions.values.filterNot(isLibrary).toSeq)
        .withTypeDefs(typeDefs.values.filterNot(isLibrary).toSeq)
    }

    override def asString(using opts: PrinterOptions): String = {
      typeDefs.map(p => prettyPrint(p._2, opts)).mkString("\n\n") +
        "\n\n-----------\n\n" +
      classes.map(p => prettyPrint(p._2, opts)).mkString("\n\n") +
        "\n\n-----------\n\n" +
        super.asString
    }

    override def transform(t: inox.transformers.DefinitionTransformer { val s: self.type }): t.t.Symbols =
      t.t match {
        case tree: Trees => SymbolTransformer(
          t.asInstanceOf[inox.transformers.DefinitionTransformer { val s: self.type; val t: tree.type }]
        ).transform(this).asInstanceOf[t.t.Symbols]

        case _ => super.transform(t)
      }

    override protected def ensureWellFormedSymbols: Unit = {
      super.ensureWellFormedSymbols
      for ((_, cd) <- classes) ensureWellFormedClass(cd)
      for ((_, td) <- typeDefs) ensureWellFormedTypeDef(td)
    }

    protected def ensureWellFormedClass(cd: ClassDef): Unit = {
      import symbols.given
      cd.parents.find(ct => !ct.isTyped(using this)).foreach { pcd =>
        throw NotWellFormedException(cd, Some(s"the parent ${pcd.id} of class ${cd.id} is not well typed."))
      }

      cd.parents.find(p => !p.tcd.cd.flags.exists(f => f == IsAbstract || f == IsExtensible)).foreach { pcd =>
        throw NotWellFormedException(cd,
          Some(s"a concrete class (${pcd.id}) cannot be extended (by ${cd.id}).")
        )
      }

      cd.fields.orderedGroupBy(_.id).find(_._2.size > 1).foreach { case (id, vds) =>
        throw NotWellFormedException(cd,
          Some(s"there are at least two fields with the same id ($id) in ${cd.id} (${vds.mkString(",")}).")
        )
      }
    }

    protected def ensureWellFormedTypeDef(td: TypeDef): Unit = {
      // TODO: Typedefs
    }

    override def equals(that: Any): Boolean = super.equals(that) && (that match {
      case sym: OOAbstractSymbols => classes == sym.classes && typeDefs == sym.typeDefs
      case _ => false
    })

    override def hashCode: Int = {
      var result = super.hashCode
      result = 31 * result + classes.hashCode
      result = 31 * result + typeDefs.hashCode
      result
    }

    def withClasses(classes: Seq[ClassDef]): Symbols
    def withTypeDefs(typeDefs: Seq[TypeDef]): Symbols

    protected class OOLookup extends Lookup {
      override def get[T <: Definition : ClassTag](name: String): Option[T] = ({
        if (classTag[ClassDef].runtimeClass.isAssignableFrom(classTag[T].runtimeClass)) find(name, classes)
        else if (classTag[TypeDef].runtimeClass.isAssignableFrom(classTag[T].runtimeClass)) find(name, typeDefs)
        else super.get[T](name)
      }).asInstanceOf[Option[T]]

      override def apply[T <: Definition : ClassTag](name: String): T = {
        if (classTag[ClassDef].runtimeClass.isAssignableFrom(classTag[T].runtimeClass)) {
          find(name, classes).getOrElse(throw ClassLookupException(FreshIdentifier(name))).asInstanceOf[T]
        } else if (classTag[TypeDef].runtimeClass.isAssignableFrom(classTag[T].runtimeClass)) {
          find(name, typeDefs).getOrElse(throw TypeDefLookupException(FreshIdentifier(name))).asInstanceOf[T]
        } else {
          super.apply[T](name)
        }
      }
    }

    override val lookup = new OOLookup
  }

  case object IsInvariant extends Flag("invariant", Seq.empty)
  case object IsAbstract extends Flag("abstract", Seq.empty)
  /** A concrete class that may be extended (see [[xlang.ConcreteParents]]). */
  case object IsExtensible extends Flag("extensible", Seq.empty)
  case object IsSealed extends Flag("sealed", Seq.empty)
  /** An abstract class that [[methods.Sealing]] sealed by adding a subclass for the subclasses unknown to the
   *  program, as its subclasses aren't all known. */
  case object IsOpen extends Flag("open", Seq.empty)
  /** The subclass that [[methods.Sealing]] adds to an open class for its unknown subclasses, when it has no
   *  state but its `__x` field: its values are identified by `__x`, so that [[TypeEncoding]] can let an unknown
   *  object extend several open classes. */
  case object IsPlaceholder extends Flag("placeholder", Seq.empty)
  case object IsCaseObject extends Flag("caseObject", Seq.empty)

  /** A concrete class that is neither a case class, an object nor a value class: on the JVM, its values are
    * compared by reference, which Stainless does not model. See [[methods.EqualityCheck]]. */
  case object IsPlainClass extends Flag("plainClass", Seq.empty)

  /** A class that overrides `equals`, which the JVM calls for `==`: [[methods.UserEquality]] replaces `==` on its
    * values by a call to the method, and [[methods.EqualityCheck]] rejects the equalities that would compare them
    * structurally. The frontend sets it. */
  case object OverridesEquals extends Flag("overridesEquals", Seq.empty)
  case class Bounds(lo: Type, hi: Type) extends Flag("bounds", Seq(lo, hi))
  case class Variance(variance: Boolean) extends Flag("variance", Seq.empty)
  case class IsTypeMemberOf(id: Identifier) extends Flag("typeMember", Seq(id))

  override def extractFlag(name: String, args: Seq[Expr]): Flag = (name, args) match {
    case ("invariant", Seq()) => IsInvariant
    case _ => super.extractFlag(name, args)
  }

  extension (tp: TypeParameter) {
    def bounds: TypeBounds = {
      val flags = tp.flags.filter { case Bounds(_, _) => false case _ => true }
      tp.flags.collectFirst { case Bounds(lo, hi) => TypeBounds(lo, hi, flags) }
        .getOrElse(TypeBounds(NothingType(), AnyType(), flags))
    }

    def lowerBound: Type = bounds.lo
    def upperBound: Type = bounds.hi

    def isCovariant: Boolean = tp.flags contains Variance(true)
    def isContravariant: Boolean = tp.flags contains Variance(false)
    def isInvariant: Boolean = tp.flags.forall { case Variance(_) => false case _ => true }
  }
}
