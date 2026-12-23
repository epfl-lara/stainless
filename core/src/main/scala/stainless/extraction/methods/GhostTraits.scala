/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import inox.collections.*

import stainless.ast.{Symbol, SymbolIdentifier}

/** Erases the ghost traits (the traits that are `@ghost`), so that extending one costs a class nothing but the
 *  proofs that its methods ask for.
 *
 *  A ghost trait only has methods, which are all ghost, so it is never executed, and it is not a type: it can only
 *  be extended. Only a trait can be `@ghost`: the frontend rejects the `@ghost` classes.
 *
 *  A trait is otherwise expensive to extend: the class is no longer an algebraic data type, its methods are
 *  dispatched, the trait is given unknown subclasses (see [[Sealing]]), and [[oo.TypeEncoding]] encodes all of it.
 *  A ghost trait needs none of this, as it has no fields and is not a type: its methods are only ever called on
 *  the values of the classes that extend it.
 *
 *  For each class `C` that extends a ghost trait `T` at the types `targs`, the phase copies into `C` each method of
 *  `T` that `C` does not override, with `targs` for the type parameters of `T`, and removes `T` from the parents
 *  of `C`:
 *
 *  {{{
 *  @ghost trait EqualsLaws[A] {
 *    @ghost def lawEqualsReflexive(a: A): {u: Unit with a == a} = ()
 *    @ghost def lawEqualsSymmetric(a1: A, a2: A): {u: Unit with (a1 == a2) ==> (a2 == a1)} = ()
 *  }
 *  class C(val x: BigInt) extends EqualsLaws[C] {
 *    override def equals(that: Any): Boolean = ...
 *    @ghost override def lawEqualsSymmetric(a1: C, a2: C): {u: Unit with (a1 == a2) ==> (a2 == a1)} = proof(a1, a2)
 *  }
 *  }}}
 *
 *  becomes
 *
 *  {{{
 *  class C(val x: BigInt) {
 *    override def equals(that: Any): Boolean = ...
 *    @ghost final def lawEqualsReflexive(a: C): {u: Unit with a == a} = ()
 *    @ghost def lawEqualsSymmetric(a1: C, a2: C): {u: Unit with (a1 == a2) ==> (a2 == a1)} = proof(a1, a2)
 *  }
 *  }}}
 *
 *  A method that the class does not override keeps the body of the trait, which has to hold for the class.
 *
 *  A method that the class overrides has to satisfy the contract that the trait gives it: its precondition
 *  (`require` and the types of its parameters), its postcondition and the type of its result. As nothing
 *  dispatches to the override, the phase adds a method to the class that checks it, with the contract of the
 *  trait and a call to the override as its body:
 *
 *  {{{
 *    @ghost final def lawEqualsSymmetricOverride(a1: C, a2: C): {u: Unit with (a1 == a2) ==> (a2 == a1)} =
 *      this.lawEqualsSymmetric(a1, a2)
 *  }}}
 *
 *  The method of the trait may have no body (`AbstractMethodBody`): the class then has to override it.
 *
 *  A call to a method of the trait on a value of the class calls the method of the class.
 *
 *  The ghost traits are then dropped. They can only be extended: the phase rejects their other uses, such as
 *  the type of a value or the bound of a type parameter.
 *
 *  With `--equals-laws` (the default), the phase also requires each class that overrides `equals` to state that it
 *  is an equivalence relation, by extending `stainless.lang.EqualsLaws` at its own type.
 *
 *  The phase runs before [[UserEquality]], so that a `==` on a type parameter of the trait calls the `equals` of
 *  the class that the method is copied into.
 */
class GhostTraits(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*
  import SymbolIdentifier.unsafeToSymbolIdentifier

  override def invalidate(id: Identifier): Unit = ()

  // Identifiers are stable across runs
  private val copyIds = MutableOrderedMap[(Identifier, Identifier), SymbolIdentifier]()
  private val checkIds = MutableOrderedMap[(Identifier, Identifier), SymbolIdentifier]()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    given s.Symbols = symbols

    val traits: Set[Identifier] =
      symbols.classes.values.filter(cd => GhostTraits.isGhostTrait(cd.flags.map(_.name))).map(_.id).toOrderedSet

    if context.options.findOptionOrDefault(optEqualsLaws) then
      val missing = symbols.classes.values.toSeq.sortBy(_.getPos).filterNot(statesEqualsLaws)
      for cd <- missing do
        val tpe = cd.id.asString + (if cd.typeArgs.isEmpty then "" else cd.typeArgs.map(_.id.asString).mkString("[", ", ", "]"))
        context.reporter.error(cd.getPos,
          s"Class ${cd.id.asString} overrides `equals`, so it must extend `${GhostTraits.equalsLaws}[$tpe]`, " +
          "which states that `equals` is an equivalence relation (or pass --equals-laws=false)")
      if missing.nonEmpty then throw ExtractionFailed()

    if traits.isEmpty then return (symbols, ExtractionSummary.NoSummary)

    def fail(pos: inox.utils.Position, msg: String): Nothing =
      context.reporter.error(pos, msg)
      throw ExtractionFailed()

    def methodsOf(id: Identifier): Seq[FunDef] = symbols.getClass(id).methods.map(symbols.getFunction(_))

    for id <- traits.toSeq.sortBy(symbols.getClass(_).getPos) do
      val cd = symbols.getClass(id)
      val name = cd.id.asString
      if cd.parents.nonEmpty then
        fail(cd.getPos, s"A ghost trait cannot extend a class or a trait ($name)")
      if cd.fields.nonEmpty then
        fail(cd.getPos, s"A ghost trait cannot have fields ($name)")
      if cd.typeMembers.nonEmpty then
        fail(cd.getPos, s"A ghost trait cannot have type members ($name)")
      for fd <- methodsOf(id) do
        if fd.flags.exists { case IsAccessor(_) | IsField(_) | IsInvariant => true case _ => false } then
          fail(fd.getPos, s"A ghost trait can only have methods (${fd.id.asString} of $name)")

    val traitMethods: Map[Identifier, FunDef] = traits.toSeq.flatMap(methodsOf).map(fd => fd.id -> fd).toOrderedMap

    def selfType(cd: ClassDef): ClassType = ClassType(cd.id, cd.typeArgs).setPos(cd)

    /** Instantiates the trees of the class of `parent` for the class of type `selfTpe` that extends `parent`. */
    def instantiator(parent: ClassType, selfTpe: ClassType) =
      val tpSubst: Map[Identifier, Type] = (symbols.getClass(parent.id).typeArgs.map(_.id) zip parent.tps).toOrderedMap
      new ConcreteOOSelfTreeTransformer(self.s, self.s):
        override def transform(tpe: Type): Type = tpe match
          case tp: TypeParameter if tpSubst contains tp.id => tpSubst(tp.id)
          case _ => super.transform(tpe)
        override def transform(e: Expr): Expr = e match
          case This(ct) if ct.id == parent.id => This(selfTpe).copiedFrom(e)
          case _ => super.transform(e)

    def positioner(pos: inox.utils.Position) = new ConcreteOOSelfTreeTransformer(self.s, self.s):
      override def transform(e: Expr): Expr = super.transform(e).setPos(pos)
      override def transform(tpe: Type): Type = super.transform(tpe).setPos(pos)
      override def transform(vd: ValDef): ValDef = super.transform(vd).setPos(pos)
      override def transform(fd: FunDef): FunDef = super.transform(fd).setPos(pos)

    // The methods that each class takes from its ghost traits, with the type at which it extends each trait
    val toCopy: Map[Identifier, Seq[(ClassType, FunDef)]] = symbols.classes.values.toSeq
      .filterNot(cd => traits(cd.id))
      .map(cd => cd.id -> cd.parents.filter(ct => traits(ct.id)).flatMap(ct => methodsOf(ct.id).map(ct -> _)))
      .filter(_._2.nonEmpty)
      .toOrderedMap

    // The methods of the ghost traits that each class overrides
    val overrides: Map[(Identifier, Identifier), FunDef] = toCopy.toSeq.flatMap { case (cid, methods) =>
      val own = symbols.getClass(cid).methods
      methods.flatMap { case (_, m) =>
        own.find(_.symbol == m.id.unsafeToSymbolIdentifier.symbol).map(id => (cid, m.id) -> symbols.getFunction(id))
      }
    }.toOrderedMap

    def methodId(cid: Identifier, m: FunDef): Identifier = overrides.get((cid, m.id)) match
      case Some(fd) => fd.id
      case None => copyIds.getOrElseUpdate((cid, m.id), SymbolIdentifier(m.id.unsafeToSymbolIdentifier.symbol))

    class Rewriter extends ConcreteOOSelfTreeTransformer(self.s, self.s):
      override def transform(tpe: Type): Type = tpe match
        case ClassType(id, _) if traits(id) =>
          fail(tpe.getPos, s"The ghost trait ${id.asString} can only be extended: it cannot be used as a type")
        case _ => super.transform(tpe)

      override def transform(e: Expr): Expr = e match
        case MethodInvocation(Super(_), id, _, _) if traitMethods contains id =>
          fail(e.getPos, s"The method ${id.asString} of a ghost trait cannot be called on `super`")

        // The method of the class of the receiver
        case MethodInvocation(rec, id, tps, args) if traitMethods contains id =>
          val m = traitMethods(id)
          val target = rec.getType match
            case ct: ClassType =>
              ct.lookupClass.toSeq.flatMap(tcd => tcd.cd +: tcd.ancestors.map(_.cd))
                .find(cd => toCopy.get(cd.id).exists(_.exists(_._2.id == id)))
                .map(cd => methodId(cd.id, m))
            case _ => None
          target match
            case Some(tid) => MethodInvocation(transform(rec), tid, tps.map(transform), args.map(transform)).copiedFrom(e)
            case None =>
              fail(e.getPos, s"The method ${id.asString} can only be called on a value of a class that extends its ghost trait")

        case _ => super.transform(e)

    val rewriter = new Rewriter

    val functions: Seq[FunDef] = symbols.functions.values.toSeq
      .filterNot(fd => traitMethods contains fd.id)
      .map(rewriter.transform)

    /** The method `m` of the ghost trait of `ct`, as a method of the class `cd` that extends `ct`. */
    def copyOf(cd: ClassDef, ct: ClassType, m: FunDef): FunDef =
      val copy = rewriter.transform(instantiator(ct, selfType(cd)).transform(exprOps.freshenSignature(m)))
      // The method of a class of the user is always checked, as no function of the user may refer to it
      val flags = copy.flags.filter {
        case IsMethodOf(_) | Library | Derived(_) | Final | Ghost => false
        case _ => true
      } ++ Seq(IsMethodOf(cd.id), Ghost) ++
        (if cd.flags contains Library then Seq(Library, Derived(Some(m.id))) else Seq(Derived(None)))
      val res = copy.copy(fullBody = exprOps.freshenLocals(copy.fullBody), flags = flags).copiedFrom(copy)
      // The trees of a trait of the library have no position to report: they are reported on the class
      if m.flags contains Library then positioner(cd.getPos).transform(res) else res

    // The methods that the classes do not override are the ones of the trait
    val copies: Seq[FunDef] = toCopy.toSeq.sortBy(_._1).flatMap { case (cid, methods) =>
      val cd = symbols.getClass(cid)
      methods.filterNot { case (_, m) => overrides contains ((cid, m.id)) }.map { case (ct, m) =>
        val copy = copyOf(cd, ct, m)
        val isAbstract = !exprOps.BodyWithSpecs(m.fullBody).hasBody
        copy.copy(
          id = methodId(cid, m),
          flags = copy.flags ++ (if isAbstract then Seq.empty else Seq(Final))
        ).setPos(cd)
      }
    }

    // An override has to satisfy the contract of the method of the trait: under the precondition of the trait,
    // it can be called, and its result has the type and the postcondition of the trait
    val checks: Seq[FunDef] = toCopy.toSeq.sortBy(_._1).flatMap { case (cid, methods) =>
      val cd = symbols.getClass(cid)
      methods.flatMap { case (ct, m) => overrides.get((cid, m.id)).map((ct, m, _)) }.map { case (ct, m, fd) =>
        if fd.params.size != m.params.size || fd.tparams.size != m.tparams.size then
          fail(fd.getPos, s"${fd.id.asString} does not have the signature of the method that it overrides")
        val copy = copyOf(cd, ct, m)
        val call = MethodInvocation(
          This(selfType(cd)).setPos(fd), fd.id, copy.typeArgs, copy.params.map(_.toVariable)
        ).setPos(fd)
        val symbol = m.id.unsafeToSymbolIdentifier.symbol
        val id = checkIds.getOrElseUpdate((cid, m.id), SymbolIdentifier(symbol.name + "Override"))
        copy.copy(
          id = id,
          fullBody = exprOps.BodyWithSpecs(copy.fullBody).withBody(call).reconstructed,
          flags = copy.flags.filterNot(_ == IsAbstract) ++ Seq(Final)
        ).setPos(fd)
      }
    }

    val classes: Seq[ClassDef] = symbols.classes.values.toSeq.filterNot(cd => traits(cd.id)).map { cd =>
      cd.fields.foreach(vd => rewriter.transform(vd.tpe))
      cd.tparams.foreach(tpd => rewriter.transform(tpd.tp))
      val parents = cd.parents.filterNot(ct => traits(ct.id))
      parents.foreach(rewriter.transform(_))
      if parents.size == cd.parents.size then cd
      else new ClassDef(cd.id, cd.tparams, parents, cd.fields, cd.flags).copiedFrom(cd)
    }

    // Type aliases and type members cannot refer to a ghost trait either
    symbols.typeDefs.values.toSeq.sortBy(_.getPos).foreach(rewriter.transform(_))

    val res = NoSymbols
      .withFunctions(functions ++ copies ++ checks)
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
      case ClassType(SymbolIdentifier(GhostTraits.equalsLaws), Seq(ClassType(id, tps))) =>
        id == cd.id && tps.collect { case tp: TypeParameter => tp.id } == cd.typeArgs.map(_.id)
      case _ => false
    }
    !(cd.flags contains OverridesEquals) || (cd +: cd.ancestors.map(_.cd)).exists(states)

/** Whether the classes that override `equals` must state that it is an equivalence relation. */
object optEqualsLaws extends inox.FlagOptionDef("equals-laws", true)

object GhostTraits:
  val equalsLaws: String = "stainless.lang.EqualsLaws"

  /** The flag of the ghost traits. The lowering of `xlang` gives it to the traits that are `@ghost`, as the later
   *  trees do not tell a trait from an abstract class.
   */
  val ghostTraitFlag: String = "ghostTrait"

  /** Whether a class with the flags of these names is a ghost trait, in the trees of `xlang` (a `@ghost` trait) and
   *  in the later ones.
   */
  def isGhostTrait(flags: Seq[String]): Boolean =
    (flags contains ghostTraitFlag) || ((flags contains "ghost") && (flags contains "trait"))

  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends GhostTraits(s)(t)
    new Impl(tr, tr)
