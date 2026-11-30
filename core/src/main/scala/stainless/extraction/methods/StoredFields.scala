/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package methods

import inox.collections.*

/** Stores the non-constructor fields of mutable classes whose initialiser reads their mutable state.
  *
  * A non-constructor field (`val x = e` in a class body) is a `@field` method, which holds its initialiser
  * and is evaluated at each access. Scala evaluates it once, when the instance is created. Both agree as
  * long as the initialiser doesn't read the mutable state of the instance, so the other fields keep this
  * encoding, and their definition is known wherever they are accessed. For a field whose initialiser reads
  * mutable state, such as `snap` in
  * {{{
  * class C(var x: BigInt) { val snap: BigInt = x }
  * }}}
  * this phase:
  * - adds an (immutable) constructor field `snap` to the class, which the `@field` method returns,
  * - evaluates the initialiser at each construction `C(e)`, which becomes
  *   `{ val x = e; val snap = x; C(x, snap) }` (without binding `e` if it is a variable or a literal), and
  * - extends the patterns of the class with a wildcard for the new field.
  *
  * The initialiser may read the constructor fields and the previous fields of the class. This is only done
  * for concrete classes without descendants, for the fields they define, and not for lazy fields, which
  * Scala evaluates at their first access, nor for member objects, which are constructed at each access
  * (see `xlang.MemberClasses`). The initialisers of the other fields that read mutable state
  * are rejected by `Sealing` (see [[MutabilityAnalyzer]]).
  */
class StoredFields(override val s: Trees)(override val t: s.type)
                  (using override val context: inox.Context)
  extends oo.CachingPhase
     with oo.NoSummaryPhase
     with SimpleFunctions
     with IdentitySorts
     with oo.SimpleClasses
     with oo.IdentityTypeDefs
     with MutabilityAnalyzer { self =>

  import s._

  private val storedFieldId = new utils.ConcurrentCached[Identifier, Identifier](id => FreshIdentifier(id.name))

  protected class TransformerContext(using symbols: Symbols) extends MutabilityAnalysis {
    import symbols.given

    override protected def checkClasses: Boolean = false

    private def isThis(e: Expr): Boolean = exprOps.exists { case _: This => true case _ => false }(e)

    /** Replaces the reads of the constructor fields and of the previous fields of `cd` in `e`, as given by
      * `fields` and `stored`. Returns `None` if `e` uses `this` in another way. */
    def instantiate(cd: ClassDef, e: Expr, fields: Map[Identifier, Expr], stored: Map[Identifier, Expr]): Option[Expr] = {
      def resolveField(id: Identifier, visited: Set[Identifier]): Option[Expr] =
        fields.get(id).orElse(stored.get(id)).orElse {
          symbols.lookupFunction(id)
            .filter(fd => fd.isField && fd.getClassId.contains(cd.id) && !visited(id))
            .flatMap(fd => rec(fd.fullBody, visited + id))
        }

      def resolve(id: Identifier, visited: Set[Identifier]): Option[Expr] = symbols.lookupFunction(id).flatMap { fd =>
        fd.flags.collectFirst { case IsAccessor(Some(fid)) => fid } match {
          case Some(fid) if fd.isGetter => resolveField(fid, visited)
          case None if fd.isField => resolveField(id, visited)
          case _ => None
        }
      }

      def rec(e: Expr, visited: Set[Identifier]): Option[Expr] = {
        var ok = true
        val res = exprOps.preMap({
          case ClassSelector(This(_), id) if fields.contains(id) => Some(fields(id))
          case MethodInvocation(This(_), id, Seq(), Seq()) =>
            val res = resolve(id, visited)
            if (res.isEmpty) ok = false
            res
          case _ => None
        }, applyRec = false)(e)
        if (ok && !isThis(res)) Some(exprOps.freshenLocals(res)) else None
      }

      rec(e, OrderedSet.empty)
    }

    /** The fields of each class that are stored, with the constructor fields that store them. */
    val storedFields: Map[Identifier, Seq[(FunDef, ValDef)]] = symbols.classes.values.flatMap { cd =>
      if (!isMutable(cd) || cd.isAbstract || cd.descendants.nonEmpty || isMemberObject(cd)) None
      else {
        val fds = cd.methods.map(symbols.getFunction)
          .filter(fd => fd.isField(isLazy = false) && fd.getFieldDefPosition.isDefined)
          .sortBy(_.getFieldDefPosition.get)

        val fields = cd.fields.map(vd => vd.id -> vd.toVariable).toOrderedMap
        val stored = fds.foldLeft(Seq.empty[(FunDef, ValDef)]) { case (stored, fd) =>
          val storedVars = stored.map { case (fd, vd) => fd.id -> vd.toVariable }.toOrderedMap
          if (readsMutableState(cd, fd) && instantiate(cd, fd.fullBody, fields, storedVars).isDefined) {
            val flags = if (fd.flags contains Ghost) Seq(Ghost) else Seq()
            stored :+ (fd -> ValDef(storedFieldId(fd.id), fd.returnType, flags).copiedFrom(fd))
          } else stored
        }

        if (stored.isEmpty) None else Some(cd.id -> stored)
      }
    }.toOrderedMap

    object transformer extends ConcreteOOSelfTreeTransformer(self.s, self.s) {
      override def transform(e: Expr): Expr = e match {
        case ClassConstructor(ct, args) if storedFields.contains(ct.id) =>
          val cd = symbols.getClass(ct.id)
          val tpMap = (cd.typeArgs zip ct.tps).toOrderedMap
          val targs = args.map(transform)
          // The arguments that are variables or literals are used as they are, the others are bound first
          val bindings = (cd.fields zip targs).map {
            case (_, arg @ (_: Variable | _: This | _: Literal[?])) => (None, arg)
            case (vd, arg) =>
              // Ghost fields, such as the identities of `xlang.OuterIdentities`, get ghost bindings
              val bvd = ValDef.fresh(vd.id.name, arg.getType).copy(flags = vd.flags.filter(_ == Ghost)).copiedFrom(arg)
              (Some(bvd -> arg), bvd.toVariable)
          }
          val values = bindings.map(_._2)
          val fields = (cd.fields.map(_.id) zip values).toOrderedMap

          val inits = storedFields(ct.id).foldLeft(Seq.empty[(ValDef, Expr)]) { case (inits, (fd, svd)) =>
            val stored = (storedFields(ct.id).map(_._1.id) zip inits.map(_._1.toVariable)).toOrderedMap
            val init = transform(typeOps.instantiateType(instantiate(cd, fd.fullBody, fields, stored).get, tpMap))
            // Marks the initialiser for the purity check of fields in `imperative.EffectsChecker`
            val marked = Annotated(init, Seq(Annotation("fieldInitializer", Seq(StringLiteral(fd.id.name))))).copiedFrom(init)
            inits :+ (ValDef.fresh(svd.id.name, typeOps.instantiateType(svd.tpe, tpMap)).copiedFrom(fd) -> marked)
          }

          val construction = ClassConstructor(ct, values ++ inits.map(_._1.toVariable)).copiedFrom(e)
          (bindings.flatMap(_._1) ++ inits).foldRight(construction: Expr) { case ((vd, value), body) =>
            Let(vd, value, body).copiedFrom(e)
          }

        case _ => super.transform(e)
      }

      override def transform(pat: Pattern): Pattern = pat match {
        case ClassPattern(binder, ct, subs) if storedFields.contains(ct.id) =>
          val wildcards = storedFields(ct.id).map(_ => WildcardPattern(None).copiedFrom(pat))
          ClassPattern(binder.map(transform), transform(ct).asInstanceOf[ClassType], subs.map(transform) ++ wildcards).copiedFrom(pat)

        case _ => super.transform(pat)
      }
    }

    def transform(fd: FunDef): FunDef = {
      val stored = fd.getClassId.flatMap(storedFields.get).flatMap(_.collectFirst { case (sfd, vd) if sfd.id == fd.id => vd })
      val nfd = stored match {
        case Some(vd) =>
          val cd = symbols.getClass(fd.getClassId.get)
          fd.copy(fullBody = ClassSelector(This(cd.typed.toType).copiedFrom(fd), vd.id).copiedFrom(fd.fullBody)).copiedFrom(fd)
        case None => fd
      }
      transformer.transform(nfd)
    }

    def transform(cd: ClassDef): ClassDef = {
      val ncd = storedFields.get(cd.id) match {
        case Some(stored) => cd.copy(fields = cd.fields ++ stored.map(_._2)).copiedFrom(cd)
        case None => cd
      }
      transformer.transform(ncd)
    }
  }

  override protected def getContext(symbols: Symbols) = new TransformerContext(using symbols)

  // The fields of a class depend on the initialisers of its fields, and the constructions and patterns of
  // a class depend on its fields
  private def classesKey(ids: Set[Identifier])(using symbols: Symbols): CacheKey = SetKey(
    ids.flatMap(symbols.lookupClass).flatMap(cd => cd.methods.toOrderedSet.flatMap(id => symbols.dependencies(id) + id) + cd.id)
  )

  override protected final val funCache = new ExtractionCache[FunDef, (FunctionResult, FunctionSummary)]({ (fd, context) =>
    val symbols = context.symbols
    given Symbols = symbols
    getDependencyKey(fd.id) + classesKey(symbols.dependencies(fd.id) ++ fd.getClassId)
  })

  override protected final val classCache = new ExtractionCache[ClassDef, (ClassResult, ClassSummary)]({ (cd, context) =>
    val symbols = context.symbols
    given Symbols = symbols
    ClassKey(cd) + classesKey(symbols.dependencies(cd.id) + cd.id)
  })

  override protected def extractFunction(context: TransformerContext, fd: FunDef): (FunDef, Unit) =
    (context.transform(fd), ())

  override protected def extractClass(context: TransformerContext, cd: ClassDef): (ClassDef, Unit) =
    (context.transform(cd), ())
}

object StoredFields {
  def apply(trees: Trees)(using inox.Context): ExtractionPipeline {
    val s: trees.type
    val t: trees.type
  } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends StoredFields(s)(t)
    new Impl(trees, trees)
  }
}
