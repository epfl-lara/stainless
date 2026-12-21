/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import inox.collections.*

import stainless.ast.{Symbol, SymbolIdentifier}

/** Erases the traits that only hold laws (`@lawTrait`), so that extending one costs a class nothing but the proofs
 *  of its laws.
 *
 *  A trait is otherwise expensive to extend: the class is no longer an algebraic data type, its methods are
 *  dispatched, the trait is given unknown subclasses (see [[Sealing]]), and [[oo.TypeEncoding]] encodes all of it.
 *  A trait that has no fields and no methods but laws needs none of this, as it has no values of its own to speak
 *  about: its laws only state properties of their parameters.
 *
 *  For each class `C` that extends a law trait `T` at the types `targs`, the phase states each law of `T` in
 *  `C`, with `targs` for the type parameters of `T`, and removes `T` from the parents of `C`:
 *
 *  {{{
 *  @lawTrait trait EqualsLaws[A] {
 *    @law def lawEqualsReflexive(a: A): Boolean = a == a
 *    @law def lawEqualsSymmetric(a1: A, a2: A): Boolean = (a1 == a2) ==> (a2 == a1)
 *  }
 *  class C(val x: BigInt) extends EqualsLaws[C] {
 *    override def equals(that: Any): Boolean = ...
 *    override def lawEqualsSymmetric(a1: C, a2: C): Boolean = { proof(a1, a2); true }
 *  }
 *  }}}
 *
 *  becomes
 *
 *  {{{
 *  class C(val x: BigInt) {
 *    override def equals(that: Any): Boolean = ...
 *    final def lawEqualsReflexive(a: C): Boolean = { true }.ensuring(res => res && a == a)
 *    def lawEqualsSymmetric(a1: C, a2: C): Boolean = {
 *      proof(a1, a2); true
 *    }.ensuring(res => res && ((a1 == a2) ==> (a2 == a1)))
 *  }
 *  }}}
 *
 *  A law that the class does not override is stated with the body `true`: the solver proves it alone. A law that
 *  the class overrides has the override as its proof, and `super.law(args)` within the class is the statement of
 *  the law. A call to a law on a value of the class calls the method of the class.
 *
 *  The law traits are then dropped. They can only be extended: the phase rejects their other uses, such as
 *  the type of a value or the bound of a type parameter.
 *
 *  With `--equals-laws` (the default), the phase also requires each class that overrides `equals` to state that it
 *  is an equivalence relation, by extending `stainless.lang.EqualsLaws` at its own type.
 *
 *  The phase runs before [[UserEquality]], so that a `==` on a type parameter of the trait in a law calls the
 *  `equals` of the class that it is stated for.
 */
class LawTraits(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*
  import SymbolIdentifier.unsafeToSymbolIdentifier

  override def invalidate(id: Identifier): Unit = ()

  private val lawTrait: Flag = Annotation(LawTraits.lawTraitAnnotation, Seq.empty)

  // Identifiers are stable across runs
  private val statedIds = MutableOrderedMap[(Identifier, Identifier), SymbolIdentifier]()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    given s.Symbols = symbols

    val traits: Set[Identifier] = symbols.classes.values.filter(_.flags contains lawTrait).map(_.id).toOrderedSet

    if context.options.findOptionOrDefault(optEqualsLaws) then
      val missing = symbols.classes.values.toSeq.sortBy(_.getPos).filterNot(statesEqualsLaws)
      for cd <- missing do
        val tpe = cd.id.asString + (if cd.typeArgs.isEmpty then "" else cd.typeArgs.map(_.id.asString).mkString("[", ", ", "]"))
        context.reporter.error(cd.getPos,
          s"Class ${cd.id.asString} overrides `equals`, so it must extend `${LawTraits.equalsLaws}[$tpe]`, " +
          "which states that `equals` is an equivalence relation (or pass --equals-laws=false)")
      if missing.nonEmpty then throw ExtractionFailed()

    if traits.isEmpty then return (symbols, ExtractionSummary.NoSummary)

    def fail(pos: inox.utils.Position, msg: String): Nothing =
      context.reporter.error(pos, msg)
      throw ExtractionFailed()

    def lawsOf(id: Identifier): Seq[FunDef] = symbols.getClass(id).methods.map(symbols.getFunction(_))

    for id <- traits.toSeq.sortBy(symbols.getClass(_).getPos) do
      val cd = symbols.getClass(id)
      val name = cd.id.asString
      if !(cd.flags contains IsAbstract) then
        fail(cd.getPos, s"Only a trait or an abstract class can be a @lawTrait ($name)")
      if cd.parents.nonEmpty then
        fail(cd.getPos, s"A @lawTrait cannot extend a class or a trait ($name)")
      if cd.fields.nonEmpty then
        fail(cd.getPos, s"A @lawTrait cannot have fields ($name)")
      if cd.typeMembers.nonEmpty then
        fail(cd.getPos, s"A @lawTrait cannot have type members ($name)")
      for fd <- lawsOf(id) do
        if !(fd.flags contains Law) then
          fail(fd.getPos, s"A @lawTrait can only have @law methods (${fd.id.asString} of $name)")
        if fd.returnType != BooleanType() then
          fail(fd.getPos, s"A law must be of type Boolean (${fd.id.asString} of $name)")
        val specced = exprOps.BodyWithSpecs(fd.fullBody)
        if !specced.hasBody then
          fail(fd.getPos, s"A law must have a body (${fd.id.asString} of $name)")
        if specced.specs.nonEmpty then
          fail(fd.getPos, s"A law of a @lawTrait cannot have a specification (${fd.id.asString} of $name)")

    val lawFunctions: Map[Identifier, FunDef] = traits.toSeq.flatMap(lawsOf).map(fd => fd.id -> fd).toOrderedMap

    def selfType(cd: ClassDef): ClassType = ClassType(cd.id, cd.typeArgs).setPos(cd)

    /** Instantiates the trees of `law`, a law of the class of `parent`, for the class of type `selfTpe` that extends
     *  `parent`, and for the type arguments `tps` of the law.
     */
    def instantiator(law: FunDef, parent: ClassType, selfTpe: ClassType, tps: Seq[Type]) =
      val tpSubst: Map[Identifier, Type] =
        (symbols.getClass(parent.id).typeArgs.map(_.id) zip parent.tps).toOrderedMap ++ (law.typeArgs.map(_.id) zip tps)
      new ConcreteOOSelfTreeTransformer(self.s, self.s):
        override def transform(tpe: Type): Type = tpe match
          case tp: TypeParameter if tpSubst contains tp.id => tpSubst(tp.id)
          case _ => super.transform(tpe)
        override def transform(e: Expr): Expr = e match
          case This(ct) if ct.id == parent.id => This(selfTpe).copiedFrom(e)
          case _ => super.transform(e)

    /** The statement of `law` for the arguments `args`. */
    def statement(law: FunDef, parent: ClassType, self: ClassType, tps: Seq[Type], args: Seq[Expr]): Expr =
      val body = exprOps.replaceFromSymbols((law.params.map(_.toVariable) zip args).toOrderedMap, law.fullBody)
      exprOps.freshenLocals(instantiator(law, parent, self, tps).transform(body))

    // The laws that each class has to state, with the type at which it extends their trait
    val toState: Map[Identifier, Seq[(ClassType, FunDef)]] = symbols.classes.values.toSeq
      .filterNot(cd => traits(cd.id))
      .map(cd => cd.id -> cd.parents.filter(ct => traits(ct.id)).flatMap(ct => lawsOf(ct.id).map(ct -> _)))
      .filter(_._2.nonEmpty)
      .toOrderedMap

    // The method of each class that states each law: an override of the user, or a new method
    val overrides: Map[(Identifier, Identifier), FunDef] = toState.toSeq.flatMap { case (cid, laws) =>
      val methods = symbols.getClass(cid).methods
      laws.flatMap { case (_, law) =>
        methods.find(_.symbol == law.id.unsafeToSymbolIdentifier.symbol).map(id => (cid, law.id) -> symbols.getFunction(id))
      }
    }.toOrderedMap

    def statedId(cid: Identifier, law: FunDef): Identifier = overrides.get((cid, law.id)) match
      case Some(fd) => fd.id
      case None => statedIds.getOrElseUpdate((cid, law.id), SymbolIdentifier(law.id.unsafeToSymbolIdentifier.symbol))

    class Rewriter(current: Option[ClassDef]) extends ConcreteOOSelfTreeTransformer(self.s, self.s):
      override def transform(tpe: Type): Type = tpe match
        case ClassType(id, _) if traits(id) =>
          fail(tpe.getPos, s"The @lawTrait ${id.asString} can only be extended: it cannot be used as a type")
        case _ => super.transform(tpe)

      override def transform(e: Expr): Expr = e match
        // The statement of the law
        case MethodInvocation(sup @ Super(ct), id, tps, args) if lawFunctions contains id =>
          val law = lawFunctions(id)
          val self = current.map(selfType).getOrElse(fail(e.getPos, "Unexpected super call outside of a class"))
          val ntps = tps.map(transform)
          val vds = (law.params zip args).map { case (vd, arg) => ValDef.fresh(vd.id.name, arg.getType).copiedFrom(arg) }
          val stmt = statement(law, ct, self, ntps, vds.map(_.toVariable)).copiedFrom(e)
          (vds zip args).foldRight(stmt) { case ((vd, arg), rest) => Let(vd, transform(arg), rest).copiedFrom(e) }

        // The law as stated in the class of the receiver
        case MethodInvocation(rec, id, tps, args) if lawFunctions contains id =>
          val law = lawFunctions(id)
          val stated = rec.getType match
            case ct: ClassType =>
              ct.lookupClass.toSeq.flatMap(tcd => tcd.cd +: tcd.ancestors.map(_.cd))
                .find(cd => toState.get(cd.id).exists(_.exists(_._2.id == id)))
                .map(cd => statedId(cd.id, law))
            case _ => None
          stated match
            case Some(sid) => MethodInvocation(transform(rec), sid, tps.map(transform), args.map(transform)).copiedFrom(e)
            case None =>
              fail(e.getPos, s"The law ${id.asString} can only be called on a value of a class that extends its trait")

        case _ => super.transform(e)

    def rewriterOf(fd: FunDef): Rewriter =
      new Rewriter(fd.flags.collectFirst { case IsMethodOf(cid) => symbols.getClass(cid) })

    // The overrides of the user are the proofs of the laws
    val proofs: Map[Identifier, (ClassDef, ClassType, FunDef)] = toState.toSeq.flatMap { case (cid, laws) =>
      laws.flatMap { case (ct, law) =>
        overrides.get((cid, law.id)).map(fd => fd.id -> (symbols.getClass(cid), ct, law))
      }
    }.toOrderedMap

    val functions: Seq[FunDef] = symbols.functions.values.toSeq.filterNot(fd => lawFunctions contains fd.id).map { fd =>
      val rewritten = rewriterOf(fd).transform(fd)
      proofs.get(fd.id) match
        case None => rewritten
        case Some((cd, ct, law)) =>
          if fd.params.size != law.params.size || fd.tparams.size != law.tparams.size || fd.returnType != BooleanType() then
            fail(fd.getPos, s"${fd.id.asString} does not have the signature of the law that it overrides")
          val stmt = statement(law, ct, selfType(cd), rewritten.typeArgs, rewritten.params.map(_.toVariable)).setPos(fd)
          val specced = exprOps.BodyWithSpecs(rewritten.fullBody).addPost
          val specs = specced.specs.map {
            case exprOps.Postcondition(l @ Lambda(Seq(vd), pred)) =>
              exprOps.Postcondition(Lambda(Seq(vd), and(pred, vd.toVariable, stmt).copiedFrom(l)).copiedFrom(l))
            case spec => spec
          }
          rewritten.copy(
            fullBody = exprOps.reconstructSpecs(specs, specced.bodyOpt, rewritten.returnType),
            flags = rewritten.flags.filterNot(_ == Law)
          ).copiedFrom(fd)
    }

    // The laws that the classes do not override hold without a proof
    val stated: Seq[FunDef] = toState.toSeq.sortBy(_._1).flatMap { case (cid, laws) =>
      val cd = symbols.getClass(cid)
      laws.filterNot { case (_, law) => overrides contains ((cid, law.id)) }.map { case (ct, law) =>
        val pos = cd.getPos
        val tparams = exprOps.freshenTypeParams(law.typeArgs).map(tp => TypeParameterDef(tp).copiedFrom(tp))
        val self = selfType(cd)
        val inst = instantiator(law, ct, self, tparams.map(_.tp))
        val params = law.params.map(vd => ValDef.fresh(vd.id.name, inst.transform(vd.tpe)).setPos(pos))
        val stmt = statement(law, ct, self, tparams.map(_.tp), params.map(_.toVariable)).setPos(pos)
        val res = ValDef.fresh("res", BooleanType().setPos(pos)).setPos(pos)
        // The law of a class of the user is always checked, as no function of the user may refer to it
        val flags = Seq(IsMethodOf(cid), Final) ++
          (if law.flags contains Ghost then Seq(Ghost) else Seq.empty) ++
          (if cd.flags contains Library then Seq(Library, Derived(Some(law.id))) else Seq(Derived(None)))
        new FunDef(
          statedId(cid, law),
          tparams,
          params,
          BooleanType().setPos(pos),
          Ensuring(
            BooleanLiteral(true).setPos(pos),
            Lambda(Seq(res), And(res.toVariable, stmt).setPos(pos)).setPos(pos)
          ).setPos(pos),
          flags
        ).setPos(pos)
      }
    }

    val classes: Seq[ClassDef] = symbols.classes.values.toSeq.filterNot(cd => traits(cd.id)).map { cd =>
      val rewriter = new Rewriter(Some(cd))
      cd.fields.foreach(vd => rewriter.transform(vd.tpe))
      cd.tparams.foreach(tpd => rewriter.transform(tpd.tp))
      val parents = cd.parents.filterNot(ct => traits(ct.id))
      parents.foreach(rewriter.transform(_))
      if parents.size == cd.parents.size then cd
      else new ClassDef(cd.id, cd.tparams, parents, cd.fields, cd.flags).copiedFrom(cd)
    }

    val res = NoSymbols
      .withFunctions(functions ++ stated)
      .withClasses(classes)
      .withSorts(symbols.sorts.values.toSeq)
      .withTypeDefs(symbols.typeDefs.values.toSeq)
    (res, ExtractionSummary.NoSummary)
  end extract

  /** Whether the class `cd`, if it overrides `equals`, states that this `equals` is an equivalence relation: the
   *  class, or one of its ancestors that `equals` is also defined on, extends `EqualsLaws` at its own type.
   */
  private def statesEqualsLaws(cd: ClassDef)(using symbols: s.Symbols): Boolean =
    def states(cd: ClassDef): Boolean = cd.parents.exists {
      case ClassType(SymbolIdentifier(LawTraits.equalsLaws), Seq(ClassType(id, tps))) =>
        id == cd.id && tps.collect { case tp: TypeParameter => tp.id } == cd.typeArgs.map(_.id)
      case _ => false
    }
    !(cd.flags contains OverridesEquals) || (cd +: cd.ancestors.map(_.cd)).exists(states)

/** Whether the classes that override `equals` must state that it is an equivalence relation. */
object optEqualsLaws extends inox.FlagOptionDef("equals-laws", true)

object LawTraits:
  val lawTraitAnnotation: String = "lawTrait"
  val equalsLaws: String = "stainless.lang.EqualsLaws"

  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends LawTraits(s)(t)
    new Impl(tr, tr)
