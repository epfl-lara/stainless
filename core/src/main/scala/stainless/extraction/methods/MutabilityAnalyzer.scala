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

    private def lookupField(cd: ClassDef, id: Identifier): Option[ValDef] =
      (cd +: cd.ancestors.map(_.cd)).iterator.flatMap(_.fields).find(_.id == id)

    private def isImmutableField(cd: ClassDef, id: Identifier): Boolean =
      lookupField(cd, id).exists(vd => !vd.flags.contains(IsVar) && !isMutableType(vd.tpe))

    private def isImmutableFieldFunction(id: Identifier): Boolean =
      symbols.lookupFunction(id).exists(fd => fd.isField && !isMutableType(fd.returnType))

    private def isImmutableAccess(cd: ClassDef, fd: FunDef): Boolean =
      isImmutableFieldFunction(fd.id) || fd.isGetter && fd.flags.exists {
        case IsAccessor(Some(fid)) => isImmutableField(cd, fid) || isImmutableFieldFunction(fid)
        case _ => false
      }

    private def classOf(e: Expr): Option[ClassDef] = e.getType.stripToplevelRefinement match {
      case ct: ClassType => symbols.lookupClass(ct.id)
      case _ => None
    }

    // A `val`, whose value doesn't change once the instance is created
    private def isStableAccess(cd: ClassDef, fd: FunDef): Boolean =
      fd.isField || fd.isGetter && fd.flags.exists {
        case IsAccessor(Some(fid)) =>
          lookupField(cd, fid).exists(vd => !vd.flags.contains(IsVar)) || symbols.lookupFunction(fid).exists(_.isField)
        case _ => false
      }

    // A path from `this` through `val`s, which always denotes the same instance or value
    private def isStablePath(e: Expr): Boolean = e match {
      case This(_) => true
      case ClassSelector(rec, id) =>
        isStablePath(rec) && classOf(rec).exists(cd => lookupField(cd, id).exists(vd => !vd.flags.contains(IsVar)))
      case MethodInvocation(rec, id, Seq(), Seq()) =>
        isStablePath(rec) && classOf(rec).exists(cd => symbols.lookupFunction(id).exists(isStableAccess(cd, _)))
      case _ => false
    }

    /** Whether the initialiser of the field `fd` of `cd` reads the mutable state of `this`: a mutable field
      * (or a field of a mutable type), directly or through a method of the class, or by passing `this`
      * to a function or to a method that may be overridden. The other fields are assumed not to, as they are
      * checked on their own. */
    def readsMutableState(cd: ClassDef, fd: FunDef): Boolean = readsMutableState(cd, fd, OrderedSet(fd.id))

    // Recursive calls are assumed not to read mutable state, as their reads are found in the body that they call.
    private def readsMutableState(cd: ClassDef, fd: FunDef, visited: Set[Identifier]): Boolean = {
      def notOverridden(callee: FunDef): Boolean =
        callee.isFinal || callee.getClassDef.exists(_.descendants.isEmpty)

      def rec(e: Expr): Boolean = e match {
        // An immutable value of a field of `this`, or of an instance reached from `this` through `val`s,
        // such as an immutable field of the outer instance of a member class
        case _ if !e.isInstanceOf[This] && isStablePath(e) && !isMutableType(e.getType) => false
        case ClassSelector(This(_), id) => !isImmutableField(cd, id)
        case MethodInvocation(This(_), id, _, args) => symbols.lookupFunction(id) match {
          case Some(callee) if isImmutableAccess(cd, callee) => args.exists(rec)
          case Some(callee) if visited(id) => args.exists(rec)
          case Some(callee) if notOverridden(callee) && callee.fullBody != NoTree(callee.returnType) =>
            args.exists(rec) || readsMutableState(cd, callee, visited + id)
          case _ => true
        }
        case _: This => true
        case Operator(es, _) => es.exists(rec)
      }

      rec(fd.fullBody)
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
          s"""|The initialiser of field ${fd.id.asString} cannot read the mutable state of ${cd.id.asString}.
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
