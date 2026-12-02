/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package methods

import inox.collections.*

/** Add `IsMutable` flag to classes that are mutable.
  *
  * Compute a fixpoint of all classes that are mutable by taking into account:
  * - setters
  * - getters to mutable types
  * - ancestors that are mutable
  * - descendants that are mutable
  * - classes that are already marked mutable
  */
trait MutabilityAnalyzer extends oo.ExtractionPipeline { self =>
  val s: Trees
  val t: s.type
  import s._

  protected class MutabilityAnalysis(using val symbols: Symbols) {

    // This function is used in the fixpoint below to gather ClassType's that
    // contain a getter whose return type is mutable.
    // For a given call to `isMutableType`, the set `mutableClasses` is fixed,
    // but may grow while computing the fixpoint below.
    private def isMutableType(tpe: Type, mutableClasses: Set[Identifier]): Boolean = {
      def rec(tpe: Type, seen: Set[Identifier]): Boolean = tpe match {
        case _ if tpe == Untyped => true
        case tp: TypeParameter => tp.flags contains IsMutable
        case TypeBounds(NothingType(), AnyType(), flags) => flags contains IsMutable
        case any: AnyType => true
        case arr: ArrayType => true
        case map: MutableMapType => true
        case ta: TypeApply if ta.isAbstract => ta.getTypeDef.flags contains IsMutable
        case ta: TypeApply => rec(ta.getType, seen)
        case UnknownType(isPure) => !isPure
        case ClassType(cid, _) if mutableClasses(cid) => true
        case ClassType(cid, _) if seen(cid) => false
        // We don't need to check for mutable fields here, as at this point every
        // field still has a getter
        case ClassType(cid, tps) =>
          val cd = symbols.getClass(cid)
          cd.fields.exists { vd =>
            vd.flags.contains(IsVar) ||
            rec(vd.getType, seen + cid)
          } ||
          cd.methods.exists { fid =>
            val fd = symbols.getFunction(fid)
            // note that setters and mutable flags are taken into account in the
            // initial state of the `mutableClasses` fixpoint, and that the getters of
            // the fields of the class are as mutable as these fields (even if they
            // widen their type, as the outer accessors of member classes, see `xlang.MemberClasses`)
            fd.isGetter && !fd.isAccessorOfParam(cd) && rec(fd.returnType, seen + cid)
          }
        case _: FunctionType => false
        case _: PiType => false
        // The base type of a RefinementType is hidden inside its ValDef, so the
        // generic NAryType case would not see it (RefinementType deconstructs with no sub-types).
        case RefinementType(vd, _) => rec(vd.tpe, seen)
        case SigmaType(params, to) => params.exists(vd => rec(vd.tpe, seen)) || rec(to, seen)
        case NAryType(tps, _) => tps.exists(rec(_, seen))
      }

      rec(tpe, OrderedSet())
    }

    private val mutableClasses: Set[Identifier] = {
      val initialClasses = symbols.classes.values.filter { cd =>
        (cd.flags contains IsMutable) || // class is marked as mutable
        (cd.methods exists (fid => symbols.getFunction(fid).isSetter)) // class contains a setter
      }.map(_.id).toOrderedSet

      inox.utils.fixpoint[Set[Identifier]] { mutableClasses =>
        mutableClasses ++
        symbols.classes.collect { case (id, cd) if isMutableType(cd.typed.toType, mutableClasses) => id } ++
        mutableClasses.flatMap { id =>
          val cd = symbols.getClass(id)
          cd.ancestors.map(_.id) ++ cd.descendants.map(_.id)
        }
      } (initialClasses)
    }

    def isMutable(cd: ClassDef) = mutableClasses(cd.id)
    def isMutableType(tpe: Type): Boolean = isMutableType(tpe, mutableClasses)

    // Throw an exception if there is a class:
    // - which extends a non-sealed class not annotated with @mutable, or
    // - a class which extends a class without respecting non-mutability of the parent type parameters
    def checkMutability(): Unit = {
      for (
        cd <- symbols.classes.values if isMutable(cd);
        act <- cd.parents; acd <- act.lookupClass;
        if !acd.cd.flags.contains(IsMutable) && !acd.cd.isSealed
      ) {
        throw MethodsException(cd,
          s"""|A mutable class (${cd.id.asString}) cannot have a non-@mutable and non-sealed parent (${acd.cd.id.asString}).
              |Please annotate ${acd.cd.id.asString} with @mutable.""".stripMargin
        )
      }

      for (
        cd <- symbols.classes.values;
        act <- cd.parents;
        acd <- act.lookupClass;
        (tpe, tp) <- act.tps zip acd.cd.tparams
        if isMutableType(tpe) && !tp.flags.contains(IsMutable)
      ) {
        throw MethodsException(cd,
          s"Cannot extend non-mutable type parameter ${tp.asString} with mutable type ${tpe.asString}."
        )
      }
    }

    /* ====================================
     *     Reads of mutable state
     * ==================================== */

    private def lookupField(cd: ClassDef, id: Identifier): Option[ValDef] =
      (cd +: cd.ancestors.map(_.cd)).iterator.flatMap(_.fields).find(_.id == id)

    private def classOf(e: Expr): Option[ClassDef] = e.getType.stripToplevelRefinement match {
      case ct: ClassType => symbols.lookupClass(ct.id)
      case _ => None
    }

    private def symbolOf(id: Identifier): Option[Symbol] = id match {
      case sid: SymbolIdentifier => Some(sid.symbol)
      case _ => None
    }

    // The methods sharing the symbol of a method override each other
    private val implementations: Map[Symbol, Seq[FunDef]] =
      symbols.functions.values.toSeq.filter(_.isMethod).flatMap(fd => symbolOf(fd.id).map(_ -> fd)).orderedGroupMap(_._1)(_._2)

    // The expressions that don't read the values of their sub-expressions, so that they may have mutable types
    private def isStructural(e: Expr): Boolean = e match {
      case _: Let | _: LetVar | _: Assignment | _: Block | _: IfExpr | _: Assert | _: Require | _: Ensuring |
           _: Annotated | _: Tuple | _: ClassConstructor | _: ADT | _: IsInstanceOf | _: AsInstanceOf => true
      case _ => false
    }

    /** The reads of mutable state of an expression: whether it may read mutable state directly, and the
      * functions it calls, which may read mutable state too. */
    private case class Reads(direct: Boolean, callees: Set[Identifier]) {
      def ++(that: Reads): Reads = Reads(direct || that.direct, callees ++ that.callees)
    }

    private object Reads {
      val none: Reads = Reads(false, OrderedSet.empty)
      val some: Reads = Reads(true, OrderedSet.empty)
      def all(reads: Iterable[Reads]): Reads = reads.foldLeft(none)(_ ++ _)
    }

    /** The reads of mutable state of `e`. It reads mutable state directly if it reads a `var` field, or the
      * contents of a value of a mutable type (as an array element), or calls a function whose implementation
      * is unknown. Fields are values that don't change, so their accessors are not followed: they are checked
      * on their own (see `checkFieldInitializers`). */
    private def readsOf(e: Expr): Reads = {
      def call(fd: FunDef): Reads =
        if (fd.isField || fd.isAccessor && fd.flags.exists {
          case IsAccessor(Some(fid)) => symbols.lookupFunction(fid).exists(_.isField)
          case _ => false
        }) Reads.none
        else if (fd.flags.contains(Extern)) Reads.some
        else Reads(false, OrderedSet(fd.id))

      def rec(e: Expr): Reads = e match {
        case ClassSelector(r, id) =>
          val isVar = classOf(r).forall(cd => lookupField(cd, id).forall(_.flags.contains(IsVar)))
          Reads(isVar, OrderedSet.empty) ++ rec(r)
        case MethodInvocation(r, id, _, args) =>
          val fd = symbols.getFunction(id)
          // The classes of the receiver may have an unknown subclass if one of them is open
          val classes = classOf(r).toSeq.flatMap(cd => cd +: cd.descendants)
          val unknown = !fd.isFinal && (classes.isEmpty || classes.exists(cd => cd.isAbstract && !cd.isSealed))
          val impls = symbolOf(id).flatMap(implementations.get).getOrElse(Seq(fd))
          Reads(unknown, OrderedSet.empty) ++ Reads.all((r +: args).map(rec)) ++ Reads.all(impls.map(call))
        case FunctionInvocation(id, _, args) => Reads.all(args.map(rec)) ++ call(symbols.getFunction(id))
        // Building a closure reads nothing, and Scala and Stainless evaluate its body at the same times
        case _: Lambda => Reads.none
        // Function values can't capture mutable state, so that they may only read the mutable state of their arguments
        case Application(f, args) =>
          Reads(args.exists(arg => isMutableType(arg.getType)), OrderedSet.empty) ++ Reads.all((f +: args).map(rec))
        case Operator(es, _) =>
          Reads(!isStructural(e) && es.exists(e => isMutableType(e.getType)), OrderedSet.empty) ++ Reads.all(es.map(rec))
      }

      rec(e)
    }

    // The functions whose evaluation may read mutable state, directly or through the functions they call
    private lazy val readingFunctions: Set[Identifier] = {
      val reads = symbols.functions.values.map { fd =>
        fd.id -> (if (fd.fullBody == NoTree(fd.returnType)) Reads.none else readsOf(fd.fullBody))
      }.toOrderedMap
      inox.utils.fixpoint[Set[Identifier]] { reading =>
        reading ++ reads.collect { case (id, r) if (r.callees & reading).nonEmpty => id }
      } (reads.collect { case (id, r) if r.direct => id }.toOrderedSet)
    }

    /** Whether the initialiser of the field `fd` of `cd` may read mutable state, directly or through the
      * functions and methods it calls. The other fields are assumed not to, as they are checked on their own. */
    def readsMutableState(cd: ClassDef, fd: FunDef): Boolean = {
      val reads = readsOf(fd.fullBody)
      reads.direct || (reads.callees & readingFunctions).nonEmpty
    }

    // Stainless evaluates the initialiser of a non-constructor field (`val` or `lazy val`) at each access,
    // while Scala evaluates it once. Both agree as long as the initialiser doesn't read the mutable state
    // of the instance. `StoredFields` stores the fields of mutable classes whose initialiser does, when it
    // can, and we throw an exception for the others.
    def checkFieldInitializers(): Unit = {
      for (
        cd <- symbols.classes.values if isMutable(cd);
        fid <- cd.methods; fd = symbols.getFunction(fid) if fd.isField
        if readsMutableState(cd, fd)
      ) {
        val reason =
          if (fd.isField(isLazy = true)) "Lazy fields of mutable classes cannot read their mutable state."
          else if (isMemberObject(cd)) "Fields of objects in mutable classes cannot read their mutable state."
          else if (cd.isAbstract) "Fields of abstract classes and traits cannot read their mutable state."
          else "Fields of mutable classes can only read their mutable state through constructor fields and previous fields."
        throw MethodsException(fd,
          s"""|The initialiser of field ${fd.id.asString} of ${cd.id.asString} may read mutable state.
              |$reason
              |Please make it a constructor parameter or a method instead.""".stripMargin
        )
      }
    }

    /** Whether `cd` is an object defined in a class (see `xlang.MemberClasses`) */
    def isMemberObject(cd: ClassDef): Boolean = cd.flags contains Annotation("memberObject", Seq.empty)

    /** Whether to check the classes, which `StoredFields` doesn't, as it runs before `Sealing`. */
    protected def checkClasses: Boolean = true

    if (checkClasses) {
      checkMutability()
      checkFieldInitializers()
    }
  }
}
