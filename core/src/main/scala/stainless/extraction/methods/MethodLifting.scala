
package stainless
package extraction
package methods

import inox.collections.*


import inox.utils.{NoPosition, Position}

class MethodLifting(override val s: Trees, override val t: oo.Trees)
                   (using override val context: inox.Context)
  extends oo.ExtractionContext
     with oo.ExtractionCaches { self =>

  import s._

  override protected final type TransformerContext = Symbols
  override protected final def getContext(symbols: s.Symbols) = symbols

  // The function cache must consider all direct overrides of the current function.
  // Note that we actually use the set of transitive overrides here as computing
  // the set of direct overrides is significantly more expensive and shouldn't improve
  // the cache hit rate that much.
  private final val funCache = new ExtractionCache[s.FunDef, t.FunDef]({ (fd, symbols) =>
    FunctionKey(fd) + SetKey(fd.flags
      .collectFirst { case s.IsMethodOf(id) => symbols.getClass(id) }.toSeq
      .flatMap { cd =>
        val descendants = cd.descendants(using symbols)
        val descendantIds = descendants.map(_.id).toOrderedSet

        val isInvariant = fd.isInvariant

        def symbolOf(fd: s.FunDef): Symbol = fd.id.asInstanceOf[SymbolIdentifier].symbol

        symbols.functions.values
          .filter(_.flags exists { case s.IsMethodOf(id) => descendantIds(id) case _ => false })
          .filter { ofd =>
            if (isInvariant) ofd.isInvariant
            else symbolOf(ofd) == symbolOf(fd) // casts are sound after checking `IsMethodOf`
          }.map(FunctionKey(_): CacheKey).toOrderedSet ++ quotientOf(cd)(symbols).map(ClassKey(_): CacheKey)
      }.toOrderedSet)
  })

  /** The quotient whose hierarchy `cd` is in, if any. */
  private def quotientOf(cd: s.ClassDef)(symbols: s.Symbols): Option[s.ClassDef] =
    (cd +: cd.ancestors(using symbols).map(_.cd))
      .find(_.flags.exists { case s.QuotientClass(_) => true case _ => false })

  // The class cache must consider all direct overrides of potential invariants function attached to the class.
  // Note that we could again use the set of transitive overrides here instead of all invariants.
  private final val classCache = new ExtractionCache[s.ClassDef, (t.ClassDef, Seq[t.FunDef])]({
    (cd, symbols) =>
      val ids = cd.descendants(using symbols).map(_.id).toOrderedSet + cd.id

      val invariants = symbols.functions.values.filter { fd =>
        (fd.flags contains s.IsInvariant) &&
        (fd.flags exists { case s.IsMethodOf(id) => ids(id) case _ => false })
      }.map(FunctionKey(_)).toOrderedSet

      ClassKey(cd) + SetKey(invariants)
  })

  private final val typeDefCache = new ExtractionCache[s.TypeDef, t.TypeDef]({
    (td, symbols) => TypeDefKey(td)
  })

  private case class Override(cid: Identifier, fid: Option[Identifier], children: Seq[Override])

  private class IdentityImpl(override val s: self.s.type, override val t: self.t.type)
    extends oo.ConcreteTreeTransformer(s, t)

  private val identity = new IdentityImpl(self.s, self.t)

  // Field types may refer to `this`, as in `{ x: C | x.outer eq this.outer }` (see `xlang.MemberClasses`)
  private class AdtTransformer(override val s: self.s.type, override val t: self.t.type, symbols: s.Symbols)
    extends BaseTransformer(s, t, symbols) {
      def this(symbols: self.s.Symbols) = this(self.s, self.t, symbols)
      var fieldsMap: Map[Identifier, (t.ValDef, Int)] = OrderedMap.empty

      override def transform(cd: s.ClassDef): t.ClassDef = {
        val env = initEnv
        val newId = transform(cd.id, env)
        val newTpeParams = cd.tparams.map(transform(_, env))
        val newParents = cd.parents.map(ct => transform(ct, env).asInstanceOf[t.ClassType])

        cd.fields.zipWithIndex.foreach { case (f, i) => fieldsMap = fieldsMap + (f.id -> (transform(f, env), i)) }
        val newFields = fieldsMap.values.toSeq.sortBy(_._2).map(_._1)
        fieldsMap = OrderedMap.empty

        val newFlags = cd.flags.map(transform(_, env))

        new t.ClassDef(newId, newTpeParams, newParents, newFields, newFlags).copiedFrom(cd)
      }

      override def transform(e: s.Expr): t.Expr = e match {
        case s.ClassSelector(s.This(_), id) => 
          assert(fieldsMap.contains(id), s"Field $id not found in previous ADT class fields")
          fieldsMap(id)._1.toVariable
        case _ => super.transform(e)
      }
  }

  private class BaseTransformer(override val s: self.s.type,
                                override val t: self.t.type,
                                val symbols: s.Symbols) extends oo.ConcreteTreeTransformer(s, t) {
    def this(symbols: self.s.Symbols) = this(self.s, self.t, symbols)

    override def transform(e: s.Expr): t.Expr = e match {
      case s.MethodInvocation(rec, id, tps, args) =>
        given s.Symbols = symbols
        val ct = rec.getTpe(stripRefinements = false).stripToplevelRefinement match {
          case ct: s.ClassType => ct
          case ta: s.TypeApply if ta.lookupTypeDef.isDefined && !ta.isAbstract =>
            ta.resolve.stripToplevelRefinement match {
              case ct: s.ClassType => ct
              case other => context.reporter.fatalError(rec.getPos, s"Unexpected type for method invocation receiver: got $other")
            }
          case other => context.reporter.fatalError(rec.getPos, s"Unexpected type for method invocation receiver: got $other")
        }
        val cid = symbols.getFunction(id).flags.collectFirst { case s.IsMethodOf(cid) => cid }.get
        val tcd = (ct.tcd +: ct.tcd.ancestors).find(_.id == cid).get
        rootCall(e, rec, id, tps, args, ct).getOrElse(
          t.FunctionInvocation(id, (tcd.tps ++ tps) map transform, (rec +: args) map transform).copiedFrom(e))

      case _ => super.transform(e)
    }

    /** The call of the method `id` on `rec` through the root declaration of its symbol, which dispatches to
      * the same override, so that the calls on a value share one term whatever the static type of the receiver.
      * Abstract classes redeclare methods to narrow their types, such as the outer accessors of
      * [[xlang.MemberClasses]], and a call through each redeclaration would be its own term, unfolded on its own.
      *
      * The call only goes through the root when the redeclarations between the static class of `rec` and the
      * root have no contract of their own and take the same parameters, so that the call checks and assumes
      * the same contract. Their return types may narrow that of the root to a class type, to which the result
      * is cast. */
    private def rootCall(e: s.Expr, rec: s.Expr, id: Identifier, tps: Seq[s.Type], args: Seq[s.Expr],
                         ct: s.ClassType)(using s.Symbols): Option[t.Expr] = id match {
      case sid: SymbolIdentifier =>
        val tcds = ct.tcd +: ct.tcd.ancestors
        val defining = tcds.flatMap(tcd => tcd.cd.methods.find(_.symbol == sid.symbol).map(tcd -> symbols.getFunction(_)))
        val roots = defining.filter { case (tcd, _) => !tcd.ancestors.exists(a => defining.exists(_._1.id == a.id)) }
        roots match {
          case Seq((rtcd, rfd)) if rfd.id != id =>
            val fd = symbols.getFunction(id)
            val tcd = tcds.find(tcd => fd.flags.contains(s.IsMethodOf(tcd.id))).get
            // the redeclarations between the static class and the root
            val between = defining.filter { case (dtcd, dfd) =>
              dfd.id != rfd.id && (dtcd.id == tcd.id || tcd.ancestors.exists(_.id == dtcd.id))
            }
            def signature(dtcd: s.TypedClassDef, dfd: s.FunDef): (Seq[s.Type], s.Type) = {
              val subst = dtcd.tpSubst ++ (dfd.typeArgs zip rfd.typeArgs)
              val paramSubst = (dfd.params zip rfd.params).map { case (vd, rvd) => vd -> rvd.toVariable }.toOrderedMap
              def tpe(tp: s.Type) = s.typeOps.instantiateType(s.typeOps.replaceFromSymbols(paramSubst, tp), subst)
              (dfd.params.map(vd => tpe(vd.tpe)), tpe(dfd.returnType))
            }
            val (rparams, rret) = signature(rtcd, rfd)
            val compatible = between.forall { case (dtcd, dfd) =>
              val (params, ret) = signature(dtcd, dfd)
              dfd.tparams.size == rfd.tparams.size && dfd.params.size == rfd.params.size &&
                exprOps.deconstructSpecs(dfd.fullBody)._1.isEmpty && params == rparams &&
                (ret == rret || ret.isInstanceOf[s.ClassType])
            }
            if (!compatible) None else {
              val call = t.FunctionInvocation(rfd.id, (rtcd.tps ++ tps) map transform,
                (rec +: args) map transform).copiedFrom(e)
              val (_, expected) = signature(tcd, fd)
              Some(if (expected == rret) call else
                t.Annotated(t.AsInstanceOf(call, transform(expected)).copiedFrom(e), Seq(t.DropVCs)).copiedFrom(e))
            }
          case _ => None
        }
      case _ => None
    }
  }

  override final def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) = {
    assert(symbols.sorts.isEmpty,
      "Unexpected sorts in method lifting: " + symbols.sorts.keySet.map(_.asString).mkString(", "))

    val classes = new scala.collection.mutable.ListBuffer[t.ClassDef]
    val functions = new scala.collection.mutable.ListBuffer[t.FunDef]
    val typeDefs = new scala.collection.mutable.ListBuffer[t.TypeDef]

    val default = new BaseTransformer(symbols)
    val classTransformer = new AdtTransformer(symbols)

    for (cd <- symbols.classes.values) {
      val (invariants, functionToOverrides) = metadata(cd.id)(symbols)

      def transformMethod(fd: FunDef)(syms: Symbols): t.FunDef = {
        val o = functionToOverrides(fd.id)
        makeFunction(o.cid, fd.id, o.children)(syms)
      }

      val funs = cd.methods(using symbols)
        .map(symbols.functions)
        .map { fd =>
          funCache.cached(fd, symbols)(transformMethod(fd)(symbols))
        }

      functions ++= funs

      val invs = invariants map { inv =>
        funCache.cached(inv, symbols)(transformMethod(inv)(symbols.withFunctions(Seq(inv))))
      }

      val (cls, fun) = classCache.cached(cd, symbols) {
        val cls = classTransformer.transform(cd.copy(flags = cd.flags ++ invariants.map(fd => HasADTInvariant(fd.id))))
        (cls, invs)
      }

      classes += cls
      functions ++= fun
    }

    functions ++= symbols.functions.values
      .filterNot(_.flags exists { case IsMethodOf(_) => true case _ => false })
      .map { fd =>
        funCache.cached(fd, symbols)(default.transform(fd))
      }

    for (td <- symbols.typeDefs.values) {
      typeDefs += typeDefCache.cached(td, symbols)(default.transform(td))
    }

    (t.NoSymbols.withFunctions(functions.toSeq).withClasses(classes.toSeq).withTypeDefs(typeDefs.toSeq), ExtractionSummary.NoSummary)
  }

  private type Metadata = (Seq[s.FunDef], Map[Identifier, Override])
  private def metadata(cid: Identifier)(symbols: s.Symbols): Metadata = {
    val overrides: Map[Symbol, Override] = {
      def rec(id: Identifier): Map[Symbol, Override] = {
        val cd = symbols.getClass(id)
        val children = cd.children(using symbols)
        val ctrees = children.map(ccd => rec(ccd.id))

        val newOverrides = cd.methods(using symbols).map { fid =>
          fid.symbol -> Override(id, Some(fid), ctrees.flatMap(_.get(fid.symbol)))
        }.toOrderedMap

        val noOverrides = ctrees.flatMap(_.keys.toOrderedSet).filterNot(newOverrides contains _).map {
          sym => sym -> Override(id, None, ctrees.flatMap(_.get(sym)))
        }

        newOverrides ++ noOverrides
      }

      rec(cid)
    }

    val funs: Map[Symbol, Map[Identifier, Override]] = {
      def rec(fo: Override): Map[Identifier, Override] = {
        val Override(_, fid, children) = fo
        children.flatMap(rec).toOrderedMap ++ fid.map(_ -> fo)
      }

      overrides.map { case (sym, o) => sym -> rec(o) }
    }

    val invariantOverrides = overrides
      .map { case (sym, o) => (o, funs(sym).toList.filter(p => symbols.getFunction(p._1).flags contains IsInvariant)) }
      .collect { case (o: Override, fs) if fs.nonEmpty => (o, fs) }
      .toSeq

    val invariants = invariantOverrides.map {
      case (o, fs @ (((id, Override(_, optFid, _))) :: _)) if o.fid.isEmpty =>
        new FunDef(
          id.freshen,
          Seq.empty,
          Seq.empty,
          BooleanType(),
          BooleanLiteral(true),
          // the invariant isn't checked when values are built if none of its overrides are
          Seq(IsInvariant, IsMethodOf(cid)) ++
            (if (fs.forall(p => symbols.getFunction(p._1).flags contains DropVCs)) Seq(DropVCs) else Seq())
        ).setPos(optFid match {
          case Some(fid) => symbols.getFunction(fid).getPos
          case None => symbols.getClass(cid).getPos
        })
      case (o, _) =>
        symbols.getFunction(o.fid.get)
    }

    val mappings = funs.flatMap(_._2) ++
      (invariantOverrides zip invariants).map { case ((o, _), fd) => fd.id -> o.copy(fid = Some(fd.id)) }

    (invariants, mappings)
  }

  private def makeFunction(cid: Identifier, fid: Identifier, cos: Seq[Override])(symbols: s.Symbols): t.FunDef = {
    val cd = symbols.getClass(cid)
    val fd = symbols.getFunction(fid)
    val tpSeq = exprOps.freshenTypeParams(cd.typeArgs).map { tp =>
      tp.copy(flags = tp.flags.filter { case Variance(_) => false case _ => true }).copiedFrom(tp)
    }
    val tpMap = (cd.typeArgs zip tpSeq).toOrderedMap

    val ct = s.ClassType(cid, tpSeq).copiedFrom(cd)
    val tcd = ct.tcd(using symbols)
    val arg = t.ValDef(FreshIdentifier("thiss"), identity.transform(ct)).copiedFrom(cd)

    object transformer extends BaseTransformer(symbols) {
      override def transform(e: self.s.Expr): self.t.Expr = e match {
        case self.s.This(ct) => arg.toVariable
        case _ => super.transform(e)
      }

      override def transform(tpe: self.s.Type): self.t.Type = tpe match {
        case tp: self.s.TypeParameter if tpMap contains tp => super.transform(tpMap(tp))
        case _ => super.transform(tpe)
      }
    }

    def firstOverrides(fo: Override): Seq[(Identifier, FunDef)] = fo match {
      case Override(cid, Some(id), _) => Seq(cid -> symbols.getFunction(id))
      case Override(_, _, children) => children.flatMap(firstOverrides)
    }

    val subCalls = (for (co <- cos) yield {
      firstOverrides(co).map { case (cid, nfd) =>
        val descendant = tcd.descendants.find(_.id == cid).get
        val descType = identity.transform(descendant.toType.copiedFrom(nfd)).asInstanceOf[t.ClassType]

        def unchecked(expr: t.Expr): t.Expr = t.Annotated(expr, Seq(t.DropVCs)).copiedFrom(expr)
        val thiss = unchecked(t.AsInstanceOf(arg.toVariable, descType).copiedFrom(arg))

        def wrap(e: t.Expr, tpe: s.Type, expected: s.Type): t.Expr =
          if (symbols.isSubtypeOf(tpe, expected)) e else (e match {
            case v: t.Variable =>
              val expectedType = transformer.transform(expected.getType(using symbols))
              t.Assume(t.IsInstanceOf(e, expectedType).copiedFrom(e),
                unchecked(t.AsInstanceOf(e, expectedType).copiedFrom(e))).copiedFrom(e)
            case _ =>
              val vd = t.ValDef.fresh("x", transformer.transform(tpe), true).copiedFrom(e)
              val expectedType = transformer.transform(expected.getType(using symbols))
              t.Let(vd, e,
                t.Assume(t.IsInstanceOf(vd.toVariable, expectedType).copiedFrom(e),
                  unchecked(t.AsInstanceOf(vd.toVariable, expectedType).copiedFrom(e))).copiedFrom(e))
          })

        val (tpe, expr) = {
          val ntpMap = descendant.tpSubst ++ (nfd.typeArgs zip fd.typeArgs)
          // The types of the overriding method may depend on its parameters, which are bound to those of `fd`
          val paramSubst: Map[s.ValDef, s.Expr] = (nfd.params zip fd.params).map { case (vd2, vd1) => vd2 -> vd1.toVariable }.toOrderedMap
          def overrideType(tpe: s.Type): s.Type =
            s.typeOps.instantiateType(s.typeOps.replaceFromSymbols(paramSubst, tpe), ntpMap)
          val args = (fd.params zip nfd.params).map { case (vd1, vd2) =>
            wrap(
              transformer.transform(vd1.toVariable),
              s.typeOps.instantiateType(vd1.tpe, tpMap),
              overrideType(vd2.tpe)
            )
          }
          (
            overrideType(nfd.returnType),
            t.FunctionInvocation(
              nfd.id,
              descType.tps ++ fd.tparams.map(tdef => transformer.transform(tdef.tp)),
              thiss +: args
            ).copiedFrom(fd)
          )
        }

        val expectedType = s.typeOps.instantiateType(fd.returnType, tpMap)
        val res = wrap(expr, tpe, expectedType)
        // The library is assumed verified, and has no positions, so the VCs of dispatching from it are
        // reported only for user overrides, at the override
        if (fd.isLibrary && (nfd.isLibrary || descendant.cd.isLibrary)) {
          (t.IsInstanceOf(arg.toVariable, descType).copiedFrom(arg), unchecked(res))
        } else {
          if (fd.getPos == NoPosition) t.exprOps.preTraversal(e => if (e.getPos == NoPosition) e.setPos(nfd.getPos))(res)
          (t.IsInstanceOf(arg.toVariable, descType).copiedFrom(arg), res)
        }
      }
    }).flatten

    val returnType = transformer.transform(fd.returnType)

    // The body of `fd` is unreachable only if every instance of `cd` is an instance of a class that
    // overrides it. Each class without an override must then be abstract and sealed, with all its
    // children fully overriding it (a child without an override inherits the body of `fd`).
    def fullyOverridden(cd: ClassDef, cos: Seq[Override]): Boolean = {
      val coMap = cos.map(co => co.cid -> co).toOrderedMap
      cd.isAbstract && cd.isSealed && cd.children(using symbols).forall { ccd =>
        coMap.get(ccd.id).exists {
          case Override(_, Some(_), _) => true
          case Override(_, None, children) => fullyOverridden(ccd, children)
        }
      }
    }

    val notFullyOverriden: Boolean = !fullyOverridden(cd, cos)

    val (specs, body) = exprOps.deconstructSpecs(fd.fullBody)

    val (conds, elze) = if (subCalls.isEmpty || notFullyOverriden) {
      val elze = body match {
        case Some(body) => transformer.transform(body)
        case None => t.NoTree(returnType).copiedFrom(fd.fullBody)
      }
      (subCalls, elze)
    } else {
      val conds :+ ((_, elze: t.Expr)) = subCalls: @unchecked
      (conds, elze)
    }

    val newSpecs = specs.map(_.transform(transformer))
    val dispatchBody = conds.foldRight(elze) { case ((cond, res), elze) =>
      t.IfExpr(cond, res, elze).setPos(Position.between(cond.getPos, elze.getPos))
    }

    val fullBody = t.exprOps.reconstructSpecs(newSpecs, Some(dispatchBody), returnType)

    // a lifted method is derived from the methods that (first) override it
    val derivedFrom = cos.flatMap(o => firstOverrides(o).map(_._2))
    val derivedFlags = derivedFrom.map(fd => t.Derived(Some(fd.id)))
    val isAccessor = derivedFrom.nonEmpty && derivedFrom.forall(_.isAccessor)
    val accessorFlag = if (isAccessor) Some(t.Annotation("accessor", Seq.empty)) else None
    val filteredFlags = fd.flags filter {
        case s.IsMethodOf(_) | s.FieldDefPosition(_) => false
        case _ => true
      } map transformer.transform
    // the methods of a quotient hierarchy are the members of the quotient (see [[innerfuns.QuotientEncoding]])
    val quotientFlag = quotientOf(cd)(symbols).map(root => t.QuotientMember(root.id))

    // we add the @inlineInvariant and @inline flags to invariant methods whose
    // class (or one descendant, or one ancestor) is annotated by @inlineInvariant
    val inlineInvariantFlags =
      if (fd.isInvariant &&
         (cd.descendants(using symbols) ++ cd.ancestors(using symbols).map(_.cd) :+ cd)
          .exists(_.flags.contains(InlineInvariant)))
        Seq(t.InlineInvariant, t.Inline)
      else
        Seq()

    new t.FunDef(
      fd.id,
      (tpSeq.map(s.TypeParameterDef(_)) ++ fd.tparams) map transformer.transform,
      arg +: (fd.params map transformer.transform),
      returnType,
      fullBody,
      (filteredFlags ++ quotientFlag ++ derivedFlags ++ accessorFlag ++ inlineInvariantFlags).distinct
    ).copiedFrom(fd)
  }
}

object MethodLifting {
  def apply(trees: Trees)(using inox.Context): ExtractionPipeline {
    val s: trees.type
    val t: trees.type
  } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends MethodLifting(s, t)
    new Impl(trees, trees)
  }
}
