/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import scala.collection.mutable

import inox.collections.*

import stainless.ast.SymbolIdentifier

/** Prepares the classes that extend `stainless.lang.Quotient`, which the frontend flags [[QuotientClass]], for
 *  their encoding as opaque sorts (see [[innerfuns.QuotientEncoding]]).
 *
 *  A quotient class `C` defines its own equality `eqv`, which `==` calls at runtime. Its values are encoded as the
 *  values of an opaque sort, whose equality is `eqv`. The encoding draws a boundary around `C`: inside, the values
 *  of `C` are its representations (the values of its fields), outside they are the opaque values. Inside the
 *  boundary lie
 *
 *    - the methods of `C` and of its descendants,
 *    - the functions of its companion object (the object with the same name), and
 *    - the laws generated here.
 *
 *  This phase flags them [[QuotientMember]] (the functions derived from them later are inside the boundary as
 *  well), checks the shape of the hierarchy and adds the laws that make the encoding sound:
 *
 *    - `eqv` is reflexive, symmetric and transitive;
 *    - every function inside the boundary that can be called from outside of it (that is not private) respects
 *      `eqv`: called with arguments of `C` that are equivalent, and with the same other arguments, it returns
 *      equivalent results if its result is a `C`, and equal ones otherwise.
 *
 *  The laws are ordinary ghost methods of the classes, with a postcondition that Stainless verifies. They are
 *  derived from `eqv` and from the functions they are about, so that they are verified with them. When Stainless
 *  cannot prove a law on its own, the user can prove it: a method of the class (or a function of the companion
 *  object) with the name and the parameters of the law gets the specification of the law, and its body is the
 *  proof. For the laws of `eqv`, it overrides one of the defaults of `stainless.lang.Quotient` (`eqvReflexive`,
 *  `eqvSymmetric(b)`, `eqvTransitive(b, c)`), which must return `true`, and whose call with `super` the frontend
 *  extracts as the property. For a congruence law, it is named `congruence_m` for the member `m`. Its own
 *  precondition must follow from the one of the law. [[DependencyGraph]] makes these proofs dependencies of the
 *  class, so that every program that uses the class has them instead of the laws they prove. Functions
 *  whose parameters or result hold values of `C` nested in other types (such as a `Set[C]`) cannot be called
 *  from outside of the boundary (see [[innerfuns.QuotientEncoding]]), so they get no law.
 */
class QuotientLaws(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    val roots = symbols.classes.values.toSeq
      .flatMap(cd => cd.flags.collectFirst { case QuotientClass(eqv) => (cd, eqv) })
      .sortBy(_._1.id.name)
    if roots.isEmpty then (symbols, ExtractionSummary.NoSummary)
    else
      val q = new Quotients(symbols, roots)
      (q.result, ExtractionSummary.NoSummary)

  private class Quotients(val symbols: s.Symbols, roots: Seq[(ClassDef, Identifier)]):
    import symbols.{*, given}

    given printerOptions: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    private val errors = mutable.ListBuffer.empty[(inox.utils.Position, String)]
    private def error(pos: inox.utils.Position, msg: String): Unit = errors += ((pos, msg))

    private def pathOf(id: Identifier): Option[Seq[String]] = id match
      case si: SymbolIdentifier => Some(si.symbol.path)
      case _ => None

    private def methodOf(fd: FunDef): Option[Identifier] = fd.flags.collectFirst { case IsMethodOf(id) => id }

    /** The members of the quotient `root`, and the classes of its hierarchy. */
    private def membersOf(root: ClassDef): (Set[Identifier], Seq[FunDef]) =
      val hierarchy = (root +: root.descendants).map(_.id).toOrderedSet
      val rootPath = pathOf(root.id)
      // The companion object is extracted as a class when it has parents, which is not supported
      classes.values.filter(cd => cd.id != root.id && pathOf(cd.id) == rootPath).foreach { cd =>
        error(cd.getPos, s"The companion object of the quotient ${root.id.asString} cannot extend classes or traits")
      }
      val members = functions.values.toSeq.filter { fd =>
        methodOf(fd) match
          case Some(cid) => hierarchy(cid)
          case None => rootPath.isDefined && pathOf(fd.id).map(_.init) == rootPath
      }
      (hierarchy, members.sortBy(fd => (fd.getPos, fd.id.name)))

    private def checkRoot(root: ClassDef, eqv: Identifier): Unit =
      if root.parents.nonEmpty then
        error(root.getPos, s"The quotient ${root.id.asString} cannot extend other classes or traits")
      lookupFunction(eqv) match
        case Some(eqvFd) =>
          val ct = root.typed.toType
          if eqvFd.tparams.nonEmpty || eqvFd.params.size != 1 || !isSubtypeOf(ct, eqvFd.params.head.tpe) ||
             eqvFd.returnType != BooleanType() then
            error(eqvFd.getPos, s"The method `eqv` of the quotient ${root.id.asString} must have the signature " +
              s"`def eqv(that: ${ct.asString}): Boolean`")
        case None =>
          error(root.getPos, s"Cannot find the method `eqv` of the quotient ${root.id.asString}")

    /** Does `tpe` hold values of the hierarchy, other than as the type itself? */
    private def nested(hierarchy: Set[Identifier], tpe: Type): Boolean =
      val top = tpe match
        case ct: ClassType if hierarchy(ct.id) => ct.tps
        case _ => Seq(tpe)
      top.exists(typeOps.exists { case ct: ClassType => hierarchy(ct.id); case _ => false })

    private def isC(hierarchy: Set[Identifier], tpe: Type): Boolean = tpe match
      case ct: ClassType => hierarchy(ct.id)
      case _ => false

    private def ghostUnit(id: SymbolIdentifier, tparams: Seq[TypeParameterDef], params: Seq[ValDef],
                          pre: Option[Expr], post: Expr, flags: Seq[Flag], pos: inox.utils.Position): FunDef =
      val res = ValDef.fresh("res", UnitType()).setPos(pos)
      val body = exprOps.withPostcondition(
        exprOps.withPrecondition(UnitLiteral().setPos(pos), pre),
        Some(Lambda(Seq(res), post).setPos(pos)))
      new FunDef(id, tparams, params, UnitType().setPos(pos), body, (Ghost +: flags).distinct).setPos(pos)

    private def lawId(root: ClassDef, name: String): SymbolIdentifier =
      SymbolIdentifier(pathOf(root.id).fold(root.id.name)(_.mkString(".")) + "." + name)

    /** The equivalence laws of `eqv`, as methods of the root. */
    private def equivalenceLaws(root: ClassDef, eqv: Identifier): Seq[FunDef] =
      val pos = root.getPos
      val ct = root.typed.toType
      val flags = Seq(IsMethodOf(root.id), QuotientMember(root.id), Derived(Some(eqv)))
      def call(a: Expr, b: Expr): Expr = MethodInvocation(a, eqv, Seq(), Seq(b)).setPos(pos)
      val ths = This(ct).setPos(pos)
      val b = ValDef.fresh("b", ct).setPos(pos)
      val c = ValDef.fresh("c", ct).setPos(pos)
      Seq(
        ghostUnit(lawId(root, "eqvReflexive"), Seq(), Seq(), None, call(ths, ths), flags, pos),
        ghostUnit(lawId(root, "eqvSymmetric"), Seq(), Seq(b), None,
          Equals(call(ths, b.toVariable), call(b.toVariable, ths)).setPos(pos), flags, pos),
        ghostUnit(lawId(root, "eqvTransitive"), Seq(), Seq(b, c), None,
          Implies(And(call(ths, b.toVariable), call(b.toVariable, c.toVariable)), call(ths, c.toVariable)).setPos(pos),
          flags, pos),
      )

    /** The congruence law of `fd`, a member of the quotient `root`, if it can be called from outside of the
     *  boundary. */
    private def congruenceLaw(root: ClassDef, eqv: Identifier, hierarchy: Set[Identifier], fd: FunDef): Option[FunDef] =
      val pos = fd.getPos
      val owner = methodOf(fd).filter(hierarchy)
      val ownerCd = owner.map(symbols.getClass(_))
      val receiverTpe = ownerCd.map(_.typed.toType)
      val sig = receiverTpe.toSeq ++ fd.params.map(_.tpe) :+ fd.returnType
      val skip = fd.id == eqv || QuotientLaws.isLawName(fd.id.name) || fd.flags.exists {
        case Private | Synthetic | IsInvariant | Law | IsAccessor(_) => true
        case Derived(_) => true
        case _ => false
      } || sig.exists(nested(hierarchy, _))
      val hasC = sig.init.exists(isC(hierarchy, _))
      if skip || !hasC then None
      else
        def eqvCall(a: Expr, b: Expr): Expr = MethodInvocation(a, eqv, Seq(), Seq(b)).setPos(pos)

        val tparams = fd.tparams.map(tpd => TypeParameterDef(tpd.tp.freshen).setPos(tpd))
        val tpMap: Map[Type, Type] = (fd.tparams.map(_.tp) zip tparams.map(_.tp)).toOrderedMap
        def inst(tpe: Type): Type = typeOps.instantiateType(tpe, tpMap.collect { case (tp: TypeParameter, t) => tp -> t })

        // The second receiver, if `fd` is a method
        val that = receiverTpe.map(tpe => ValDef.fresh("that", tpe).setPos(pos))
        // Each parameter, and its copy if it is a `C`
        val params = fd.params.map { vd =>
          val p1 = vd.freshen.copy(tpe = inst(vd.tpe)).setPos(vd)
          val p2 = if isC(hierarchy, vd.tpe) then Some(ValDef.fresh(vd.id.name + "2", p1.tpe).setPos(vd)) else None
          (vd, p1, p2)
        }
        val args1 = params.map(_._2.toVariable)
        val args2 = params.map { case (_, p1, p2) => p2.getOrElse(p1).toVariable }
        val tps = tparams.map(_.tp)

        def instSpec(e: Expr, receiver: Option[Expr], args: Seq[Expr]): Expr =
          val subst: Map[Variable, Expr] = (fd.params.map(_.toVariable) zip args).toOrderedMap
          val replaced = exprOps.replaceFromSymbols(subst, e)
          val withThis = receiver.fold(replaced)(r => exprOps.postMap {
            case _: This => Some(r)
            case _ => None
          }(replaced))
          typeOps.instantiateType(withThis, tpMap.collect { case (tp: TypeParameter, t) => tp -> t })

        val ths = receiverTpe.map(tpe => This(tpe.asInstanceOf[ClassType]).setPos(pos))
        val equivalences =
          (ths zip that).map { case (a, b) => eqvCall(a, b.toVariable) }.toSeq ++
          params.collect { case (_, p1, Some(p2)) => eqvCall(p1.toVariable, p2.toVariable) }
        val pres = exprOps.preconditionOf(fd.fullBody).toSeq.flatMap { pre =>
          Seq(instSpec(pre, ths, args1), instSpec(pre, that.map(_.toVariable), args2))
        }

        def call(receiver: Option[Expr], args: Seq[Expr]): Expr = receiver match
          case Some(r) => MethodInvocation(r, fd.id, tps, args).setPos(pos)
          case None => FunctionInvocation(fd.id, tps, args).setPos(pos)
        val r1 = call(ths, args1)
        val r2 = call(that.map(_.toVariable), args2)
        val post =
          if isC(hierarchy, fd.returnType) then eqvCall(r1, r2)
          else Equals(r1, r2).setPos(pos)

        val lawOwner = ownerCd.getOrElse(root)
        val flags = owner.map(IsMethodOf(_)).toSeq ++ Seq(QuotientMember(root.id), Derived(Some(fd.id)))
        val law = ghostUnit(lawId(lawOwner, "congruence_" + fd.id.name), tparams,
          that.toSeq ++ params.flatMap { case (_, p1, p2) => p1 +: p2.toSeq },
          Some(andJoin(equivalences ++ pres)), post, flags, pos)
        Some(law)

    /** The member that the user wrote to prove `law`: a method of the same class, or a function of the companion
     *  object, with the same name. */
    private def userLaw(law: FunDef, members: Seq[FunDef], rootPath: Option[Seq[String]]): Option[FunDef] =
      val owner = methodOf(law)
      members.find(fd => fd.id.name == law.id.name && methodOf(fd) == owner)

    /** The proof `user` of `law`, with the precondition of `law`, which must imply the one of `user`, and the
     *  postcondition of `law` added to the one of `user`. */
    private def mergeLaw(law: FunDef, user: FunDef): Option[FunDef] =
      val pos = user.getPos
      if user.tparams.size != law.tparams.size || user.params.size != law.params.size then
        error(pos, s"The law ${user.id.asString} must have the type parameters and parameters " +
          law.tparams.map(_.asString).mkString("[", ", ", "]") + law.params.map(_.asString).mkString("(", ", ", ")"))
        None
      else
        val tpMap: Map[TypeParameter, Type] = (law.tparams.map(_.tp) zip user.tparams.map(_.tp)).toOrderedMap
        val lawParams = law.params.map(vd => vd.copy(tpe = typeOps.instantiateType(vd.tpe, tpMap)))
        (lawParams zip user.params).find((l, u) => !isSubtypeOf(l.tpe, u.tpe) || !isSubtypeOf(u.tpe, l.tpe)) match
          case Some((l, u)) =>
            error(u.getPos, s"The parameter `${u.id.name}` of the law ${user.id.asString} must have type ${l.tpe.asString}")
            None
          case None =>
            val subst: Map[Variable, Expr] = (law.params.map(_.toVariable) zip user.params.map(_.toVariable)).toOrderedMap
            def adapt(e: Expr): Expr = exprOps.replaceFromSymbols(subst, typeOps.instantiateType(e, tpMap))
            val lawPre = exprOps.preconditionOf(law.fullBody).map(adapt)
            val lawPost = exprOps.postconditionOf(law.fullBody).get.body
            val res = exprOps.postconditionOf(user.fullBody).map(_.params.head)
              .getOrElse(ValDef.fresh("res", user.returnType).setPos(pos))
            val userPost = exprOps.postconditionOf(user.fullBody).map(_.body)
            // The precondition of the proof must follow from the one of the law, which would be weakened otherwise
            val userPre = exprOps.preconditionOf(user.fullBody)
            val body0 = exprOps.withoutSpecs(user.fullBody).getOrElse(NoTree(user.returnType).setPos(pos))
            val body = userPre.fold(body0)(pre =>
              Assert(pre, Some("The precondition of the law implies the one of its proof"), body0).setPos(pre))
            val newBody = exprOps.withPostcondition(
              exprOps.withPrecondition(body, lawPre),
              // An override of a law of `stainless.lang.Quotient` must also return `true`
              Some(Lambda(Seq(res), andJoin(
                userPost.toSeq ++ Option.when(user.returnType == BooleanType())(res.toVariable) :+ adapt(lawPost)
              )).setPos(pos)))
            Some(user.copy(fullBody = newBody, flags = (user.flags :+ Ghost).distinct).copiedFrom(user))

    lazy val result: s.Symbols =
      val tagged = MutableOrderedMap.empty[Identifier, FunDef]
      val laws = mutable.ListBuffer.empty[FunDef]
      roots.foreach { case (root, eqv) =>
        checkRoot(root, eqv)
        val (hierarchy, members) = membersOf(root)
        members.foreach { fd =>
          tagged.get(fd.id).orElse(Some(fd)).foreach { fd0 =>
            if fd0.flags.exists { case QuotientMember(r) => r != root.id; case _ => false } then
              error(fd.getPos, s"${fd.id.asString} is a member of two quotients")
            else tagged(fd.id) = fd0.copy(flags = (fd0.flags :+ QuotientMember(root.id)).distinct).copiedFrom(fd0)
          }
        }
        val rootPath = pathOf(root.id)
        (equivalenceLaws(root, eqv) ++ members.flatMap(congruenceLaw(root, eqv, hierarchy, _))).foreach { law =>
          userLaw(law, members, rootPath) match
            case Some(user) => mergeLaw(law, tagged(user.id)).foreach(merged => tagged(user.id) = merged)
            case None => laws += law
        }
      }
      if errors.nonEmpty then
        errors.toSeq.sortBy(_._1).foreach { case (pos, msg) => context.reporter.error(pos, msg) }
        throw ExtractionFailed()
      symbols.withFunctions(tagged.values.toSeq ++ laws.toSeq)

object QuotientLaws:
  /** The names of the laws, which the user may define to prove them. */
  def isLawName(name: String): Boolean =
    name == "eqvReflexive" || name == "eqvSymmetric" || name == "eqvTransitive" || name.startsWith("congruence_")

  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends QuotientLaws(s)(t)
    new Impl(tr, tr)
