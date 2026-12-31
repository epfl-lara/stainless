/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package innerfuns

import scala.collection.mutable

import inox.collections.*

import stainless.ast.SymbolIdentifier

/** Encodes the quotient classes (the classes that extend `stainless.lang.Quotient`, flagged [[QuotientClass]]) as
 *  opaque Inox sorts (flagged [[IsQuotient]]), whose equality is the `eqv` method of the class, which `==` calls at
 *  runtime. It first adds the laws that make this encoding sound.
 *
 *  '''The boundary.''' The encoding draws a boundary around a quotient class `C`: inside, the values of `C` are its
 *  representations (the values of its fields), outside they are the opaque values. Inside the boundary lie the
 *  members of the quotient:
 *
 *    - the methods of `C` and of its descendants, which [[methods.MethodLifting]] flags [[QuotientMember]],
 *    - the functions of its companion object (the object with the same name),
 *    - the invariant of the sort of `C`,
 *    - the functions derived from these, and
 *    - the laws generated here.
 *
 *  '''The laws.''' The representation picked by `rep` can only be observed through functions that respect `eqv`,
 *  which is what Inox assumes of every function when it reads a value that is built from a representation as that
 *  representation (see [[inox.ast.Definitions.IsQuotient]]). This phase generates the laws that say so:
 *
 *    - `eqv` is reflexive, symmetric and transitive;
 *    - every member that can be called from outside of the boundary respects `eqv`: called with arguments of `C`
 *      that are equivalent, and with the same other arguments, it returns equivalent results if its result is a
 *      `C`, and equal ones otherwise. Its precondition respects `eqv` as well: where it holds of some arguments, it
 *      holds of the equivalent ones;
 *    - so does the constructor of each class of the hierarchy with a field of `C`: replacing these fields of a
 *      value by equivalent ones gives an equivalent value, which satisfies the invariant of the class.
 *
 *  The members that take a `C` and that no law is about (the private and the synthetic ones, such as the `copy`
 *  method of a case class) cannot be called from outside of the boundary. Neither can those whose parameters or
 *  result hold values of `C` nested in other types (such as a `Set[C]`), which cannot be converted.
 *
 *  The laws are ghost functions with a postcondition that Stainless verifies, derived from the functions they are
 *  about, so that they are verified with them. Until they are proven, the other verification conditions assume
 *  them, as they assume the postconditions of the functions they call. When Stainless cannot prove a law on its
 *  own, the user can prove it: a method of the class (or a function of the companion object) with the name and the
 *  parameters of the law gets the specification of the law, and its body is the proof. For the laws of `eqv`, it
 *  overrides one of the defaults of `stainless.lang.Quotient` (`eqvReflexive`, `eqvSymmetric(b)`,
 *  `eqvTransitive(b, c)`), which must return `true`, and whose call with `super` the frontend extracts as the
 *  property. For a congruence law, it is named `congruence_m` for the member `m`, or for the class `m` whose
 *  constructor the law is about. Its own precondition must follow from the one of the law.
 *  [[methods.DependencyGraph]] makes these proofs dependencies of the class, so that every program that uses the
 *  class has them instead of the laws they prove.
 *
 *  '''The encoding.''' The sort `R` of a quotient class, which the previous phases built, keeps the
 *  representations of its values. This phase adds the sort `Q` of the quotient, with a single constructor
 *  `abs(rep: R)`, whose equivalence is the `eqv` of the class: Inox makes `abs` map equivalent representations to
 *  the same value, and `rep` pick a representation of each value. The laws are proven on `R`, whose equality is
 *  structural, which is why the class's own sort isn't the quotient.
 *
 *  Inside the boundary, the class is still `R`. Everywhere else, it becomes `Q`. The values cross the boundary at
 *  the calls between the two sides, and at the constructions and field selections of the sorts defined on the
 *  other side: a value of the class itself is converted with `abs` and `rep`, and a value that holds values of the
 *  class in another type (a `Set`, a list) is rejected, as it cannot be converted. The type arguments of a call are
 *  those seen by the callee, so that a generic function compares the values of the class with `eqv` when it is
 *  called outside the boundary of the quotient, and the type arguments of a construction or of a pattern are those
 *  seen by the caller.
 *
 *  Outside of the boundary, the fields of the class cannot be selected or matched, and the subclasses of a
 *  quotient hierarchy cannot be tested. Inside of it, values of the class are compared structurally, while `==`
 *  calls `eqv` at runtime, so `==` and the sets, bags and map keys of values of the class are rejected there.
 */
class QuotientEncoding(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    val roots = symbols.sorts.values.toSeq.flatMap(sort => sort.flags.collectFirst { case QuotientClass(eqv) => sort -> eqv })
    checkEncoded(symbols, roots.map(_._1.id).toOrderedSet)
    if roots.isEmpty then (symbols, ExtractionSummary.NoSummary)
    else
      val laws = new Laws(symbols, roots.sortBy(_._1.id.name))
      (new Encoding(laws.result, roots, laws.withoutLaw).result, ExtractionSummary.NoSummary)

  private def pathOf(id: Identifier): Option[Seq[String]] = id match
    case si: SymbolIdentifier => Some(si.symbol.path)
    case _ => None

  /** Rejects the quotients that are not in `roots`, as they did not become sorts. */
  private def checkEncoded(symbols: s.Symbols, roots: Set[Identifier]): Unit =
    val missing = symbols.functions.values.toSeq
      .flatMap(fd => fd.flags.collectFirst { case QuotientMember(root) if !roots(root) => (root, fd) })
      .sortBy(_._2.getPos).distinctBy(_._1)
    if missing.nonEmpty then
      missing.foreach { (root, fd) =>
        context.reporter.error(fd.getPos, s"The quotient ${root.name} must be sealed, and its subclasses cannot extend " +
          "other classes or traits")
      }
      throw ExtractionFailed()

  /** The side of a function: inside the boundary of a quotient, or outside of every boundary. */
  private type View = Option[Identifier]

  /** The boundaries of the quotients `roots`. */
  private class Boundaries(symbols: s.Symbols, roots: Seq[ADTSort]):
    private val quotients = roots.map(_.id).toOrderedSet
    private val byPath: Map[Seq[String], Identifier] = roots.flatMap(r => pathOf(r.id).map(_ -> r.id)).toOrderedMap
    private val invariants: Map[Identifier, Identifier] =
      roots.flatMap(r => r.flags.collect { case HasADTInvariant(id) => id -> r.id }).toOrderedMap
    private val cache = MutableOrderedMap.empty[Identifier, View]

    /** The quotient whose boundary `id` is in, if any. */
    def viewOf(id: Identifier): View = cache.getOrElseUpdate(id, {
      cache(id) = None // in case of cycles in `Derived`
      symbols.lookupFunction(id).flatMap { fd =>
        fd.flags.collectFirst { case QuotientMember(root) => root }
          .orElse(invariants.get(id))
          .orElse(pathOf(id).flatMap(path => byPath.get(path.init)))
          .orElse(fd.flags.collectFirst { case Derived(Some(from)) => from }.flatMap(viewOf))
      }.filter(quotients)
    })

  /** Generates the laws of the quotients `roots`, and adds their specifications to the user's proofs of them. */
  private class Laws(val symbols: s.Symbols, roots: Seq[(ADTSort, Identifier)]):
    import symbols.{*, given}

    given printerOptions: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    private val errors = mutable.ListBuffer.empty[(inox.utils.Position, String)]
    private def error(pos: inox.utils.Position, msg: String): Unit = errors += ((pos, msg))

    private val boundaries = new Boundaries(symbols, roots.map(_._1))
    private val membersOf: Map[Identifier, Seq[FunDef]] =
      val members = functions.values.toSeq.sortBy(fd => (fd.getPos, fd.id.name))
      roots.map((root, _) => root.id -> members.filter(fd => boundaries.viewOf(fd.id) == Some(root.id))).toOrderedMap

    /** Is `tpe` the quotient `root`, or one of its subclasses? */
    private def isC(root: Identifier, tpe: Type): Boolean = typeOps.stripRefinements(tpe) match
      case ADTType(id, _) => id == root
      case _ => false

    /** Does `tpe` hold values of the quotient `root`, other than as the type itself? */
    private def nested(root: Identifier, tpe: Type): Boolean =
      val top = typeOps.stripRefinements(tpe) match
        case ADTType(`root`, tps) => tps
        case other => Seq(other)
      top.exists(typeOps.exists { case ADTType(id, _) => id == root; case _ => false })

    /** Is `fd` only called inside of the boundary, so that it needs no law? */
    private def isInternal(fd: FunDef): Boolean =
      invariants(fd.id) || isFieldAccessor(fd) || fd.flags.exists { case Private | Synthetic => true; case _ => false }

    /** Is `fd` the accessor of a field, and not a method that is implemented by the fields of the subclasses? */
    private def isFieldAccessor(fd: FunDef): Boolean =
      fd.flags.exists(_.name == "accessor") && !fd.flags.exists { case Derived(_) => true; case _ => false }

    /** The functions that make up the invariants of the quotients: each one dispatches to the invariants of the
     *  subclasses, which it is derived from, or is the conjunction of several invariants. */
    private val invariants: Set[Identifier] =
      def components(id: Identifier): Set[Identifier] =
        val fd = getFunction(id)
        val derived = fd.flags.collect { case Derived(Some(from)) => from }
        if derived.nonEmpty || fd.flags.exists { case QuotientMember(_) => true; case _ => false } then derived.toOrderedSet
        else exprOps.collect[Identifier] {
          case FunctionInvocation(id, _, _) => OrderedSet(id)
          case _ => OrderedSet()
        }(fd.fullBody)
      inox.utils.fixpoint((ids: Set[Identifier]) => ids ++ ids.flatMap(components)) {
        roots.flatMap(_._1.flags.collect { case HasADTInvariant(id) => id }).toOrderedSet
      }

    /** The constructors of the class that defines the member `fd` of `root`, if it is a method. */
    private def ownerOf(root: ADTSort, fd: FunDef): Option[Set[Identifier]] =
      Option.when(fd.flags.exists { case QuotientMember(_) => true; case _ => false }) {
        fd.params.head.tpe match
          case RefinementType(_, pred) =>
            exprOps.collect[Identifier] { case IsConstructor(_, id) => OrderedSet(id); case _ => OrderedSet() }(pred)
          case _ => root.constructors.map(_.id).toOrderedSet
      }

    /** The members that take values of the quotient, and that no law is about. */
    val withoutLaw: Set[Identifier] = membersOf.toSeq.flatMap { (root, members) =>
      members.filter(fd => isInternal(fd) && fd.params.exists(vd => isC(root, vd.tpe))).map(_.id)
    }.toOrderedSet

    /** The function that states a law, which is derived from `about`. It is a member of the same class as `about`, or
     *  of the companion object as well. */
    private def law(root: ADTSort, about: Identifier, isMethod: Boolean, name: String,
                    tparams: Seq[TypeParameterDef], params: Seq[ValDef], pre: Option[Expr], post: Expr,
                    pos: inox.utils.Position): FunDef =
      val id = SymbolIdentifier((pathOf(root.id).getOrElse(Seq(root.id.name)) :+ name).mkString("."))
      val res = ValDef.fresh("res", UnitType()).setPos(pos)
      val body = exprOps.withPostcondition(
        exprOps.withPrecondition(UnitLiteral().setPos(pos), pre),
        Some(Lambda(Seq(res), post).setPos(pos)))
      new FunDef(id, tparams, params, UnitType().setPos(pos), body,
        Seq(Ghost, Derived(Some(about))) ++ Option.when(isMethod)(QuotientMember(root.id))).setPos(pos)

    private def freshTypeParams(tparams: Seq[TypeParameterDef]): (Seq[TypeParameterDef], Map[TypeParameter, Type]) =
      val fresh = tparams.map(tpd => TypeParameterDef(tpd.tp.freshen).copiedFrom(tpd))
      (fresh, (tparams.map(_.tp) zip fresh.map(_.tp)).toOrderedMap)

    private def eqvCall(eqv: Identifier, tps: Seq[Type], a: Expr, b: Expr, pos: inox.utils.Position): Expr =
      FunctionInvocation(eqv, tps, Seq(a, b)).setPos(pos)

    private def checkEqv(root: ADTSort, eqv: Identifier): Unit =
      val fd = getFunction(eqv)
      val valid = fd.tparams.size == root.tparams.size && fd.params.size == 2 && fd.returnType == BooleanType() &&
        fd.params.forall(vd => vd.tpe == ADTType(root.id, fd.tparams.map(_.tp)))
      if !valid then
        val tpe = ADTType(root.id, root.tparams.map(_.tp)).asString
        error(fd.getPos, s"The method `eqv` of the quotient ${root.id.asString} must have the signature " +
          s"`def eqv(that: $tpe): Boolean`")

    private def equivalenceLaws(root: ADTSort, eqv: Identifier): Seq[FunDef] =
      val pos = root.getPos
      def equivalenceLaw(name: String, others: String*)(post: (Expr, Seq[Expr], (Expr, Expr) => Expr) => Expr): FunDef =
        val (tparams, _) = freshTypeParams(root.tparams)
        val tps = tparams.map(_.tp)
        val thiss +: vds = ("thiss" +: others).map(ValDef.fresh(_, ADTType(root.id, tps).setPos(pos)).setPos(pos)): @unchecked
        law(root, eqv, true, name, tparams, thiss +: vds, None,
          post(thiss.toVariable, vds.map(_.toVariable), eqvCall(eqv, tps, _, _, pos)).setPos(pos), pos)
      Seq(
        equivalenceLaw("eqvReflexive") { (a, _, eqv) => eqv(a, a) },
        equivalenceLaw("eqvSymmetric", "b") { case (a, Seq(b), eqv) => Equals(eqv(a, b), eqv(b, a)); case _ => ??? },
        equivalenceLaw("eqvTransitive", "b", "c") {
          case (a, Seq(b, c), eqv) => Implies(And(eqv(a, b), eqv(b, c)).setPos(pos), eqv(a, c))
          case _ => ???
        })

    /** The law of the constructor `cons` of the quotient `root`, if it takes values of the quotient and can be
     *  called from outside of the boundary: its parameters are a value that is built by `cons`, and the values that
     *  replace the fields of this value that are values of the quotient. */
    private def constructorLaw(root: ADTSort, eqv: Identifier, cons: ADTConstructor): Option[FunDef] =
      val pos = cons.getPos
      if cons.fields.exists(vd => nested(root.id, vd.tpe)) || !cons.fields.exists(vd => isC(root.id, vd.tpe)) then None
      else
        val (tparams, tpMap) = freshTypeParams(root.tparams)
        val tps = tparams.map(_.tp)
        val tpe = ADTType(root.id, tps).setPos(pos)
        val v = ValDef.fresh("v", tpe).setPos(pos)
        val thiss = ValDef.fresh("thiss",
          if root.constructors.size == 1 then tpe
          else RefinementType(v, IsConstructor(v.toVariable, cons.id).setPos(pos)).setPos(pos)).setPos(pos)

        // Each field, and the value that replaces it if it is a `C`
        val fields = cons.fields.map { vd =>
          val replacement = Option.when(isC(root.id, vd.tpe)) {
            ValDef.fresh(vd.id.name + "2", typeOps.instantiateType(vd.tpe, tpMap)).setPos(vd)
          }
          (vd, replacement)
        }
        def field(vd: ValDef): Expr = ADTSelector(thiss.toVariable, vd.id).setPos(pos)
        val args = fields.map((vd, vd2) => vd2.fold(field(vd))(_.toVariable))
        val equivalences = fields.collect { case (vd, Some(vd2)) => eqvCall(eqv, tps, field(vd), vd2.toVariable, pos) }

        // The invariant of the new value is part of the postcondition, where a proof of the law can help to show
        // it, if it only reads the fields. The construction checks it in any case.
        val argOf: Map[Identifier, Expr] = (cons.fields.map(_.id) zip args).toOrderedMap
        val newInvariants = membersOf(root.id)
          .filter(fd => invariants(fd.id) && (fd.params match
            case Seq(vd) => vd.tpe match
              case RefinementType(v, IsConstructor(v2: Variable, id)) => v2 == v.toVariable && id == cons.id
              case tpe => isC(root.id, tpe)
            case _ => false))
          .flatMap { fd =>
            val self = fd.params.head.toVariable
            val inv = exprOps.preMap {
              case ADTSelector(`self`, id) => argOf.get(id)
              case _ => None
            }(typeOps.instantiateType(fd.fullBody, (fd.tparams.map(_.tp) zip tps).toOrderedMap))
            Option.when(!exprOps.variablesOf(inv).exists(_.id == self.id))(inv)
          }
        val post = andJoin(newInvariants :+
          eqvCall(eqv, tps, thiss.toVariable, ADT(cons.id, tps, args).setPos(pos), pos))

        val name = "congruence_" + cons.id.name
        Some(law(root, eqv, true, name, tparams, thiss +: fields.flatMap(_._2), Some(andJoin(equivalences)),
          post, pos))

    /** The congruence law of `fd`, a member of the quotient `root`, if it can be called from outside of the
     *  boundary. */
    private def congruenceLaw(root: ADTSort, eqv: Identifier, fd: FunDef): Option[FunDef] =
      val pos = fd.getPos
      val skip = fd.id == eqv || isInternal(fd) || (fd.params.map(_.tpe) :+ fd.returnType).exists(nested(root.id, _))
      if skip || !fd.params.exists(vd => isC(root.id, vd.tpe)) then None
      else
        val (tparams, tpMap) = freshTypeParams(fd.tparams)
        val tps = tparams.map(_.tp)
        val rootTps = tps.take(root.tparams.size)

        // Each parameter, and the equivalent value if it is a `C`
        val (params, _) = fd.params.foldLeft((Seq.empty[(ValDef, Option[ValDef])], OrderedMap.empty[Variable, Expr])) {
          case ((params, subst), vd) =>
            val tpe = typeOps.replaceFromSymbols(subst, typeOps.instantiateType(vd.tpe, tpMap))
            val p1 = vd.freshen.copy(tpe = tpe).setPos(vd)
            val name2 = if vd.id.name == "thiss" then "that" else vd.id.name + "2"
            val p2 = Option.when(isC(root.id, vd.tpe))(ValDef.fresh(name2, tpe).setPos(vd))
            val inst = vd.toVariable.copy(tpe = typeOps.instantiateType(vd.tpe, tpMap))
            (params :+ (p1, p2), subst + (inst -> p1.toVariable))
        }
        val args1 = params.map(_._1.toVariable)
        val args2 = params.map((p1, p2) => p2.getOrElse(p1).toVariable)

        // The precondition is only assumed of the first arguments, and must follow for the second ones. It is part
        // of the postcondition, where a proof of the law can help to show it.
        val pre = exprOps.preconditionOf(fd.fullBody)
        def preOf(args: Seq[Expr]): Option[Expr] = pre.map { e =>
          val subst: Map[Variable, Expr] = (fd.params.map(_.toVariable) zip args).toOrderedMap
          typeOps.instantiateType(exprOps.replaceFromSymbols(subst, e), tpMap)
        }
        def equivalent(tpe: Type, a: Expr, b: Expr): Expr = typeOps.stripRefinements(tpe) match
          case ADTType(id, tps) if id == root.id => eqvCall(eqv, tps, a, b, pos)
          case _ => Equals(a, b).setPos(pos)

        val equivalences = params.collect { case (p1, Some(p2)) => equivalent(p1.tpe, p1.toVariable, p2.toVariable) }
        val sameResult = equivalent(typeOps.instantiateType(fd.returnType, tpMap),
          FunctionInvocation(fd.id, tps, args1).setPos(pos), FunctionInvocation(fd.id, tps, args2).setPos(pos))

        Some(law(root, fd.id, ownerOf(root, fd).nonEmpty, "congruence_" + fd.id.name, tparams,
          params.flatMap((p1, p2) => p1 +: p2.toSeq), Some(andJoin(equivalences ++ preOf(args1))),
          andJoin(preOf(args2).toSeq :+ sameResult), pos))

    /** The member that the user wrote to prove `law`: a method of the same class, or a function of the companion
     *  object, with the same name. */
    private def userLaw(root: ADTSort, law: FunDef, candidates: Seq[FunDef]): Option[FunDef] =
      val named = candidates.filter(fd => fd.id.name == law.id.name && ownerOf(root, fd) == ownerOf(root, law))
      named.find(_.params.size == law.params.size).orElse(named.headOption)

    /** The proof `user` of `law`, with the precondition of `law`, which must imply the one of `user`, and the
     *  postcondition of `law` added to the one of `user`. */
    private def mergeLaw(law: FunDef, user: FunDef): Option[FunDef] =
      val pos = user.getPos
      if user.tparams.size != law.tparams.size || user.params.size != law.params.size then
        error(pos, s"The law ${user.id.asString} must have the type parameters and parameters " +
          law.tparams.map(_.asString).mkString("[", ", ", "]") + law.params.filterNot(_.id.name == "thiss").map(_.asString).mkString("(", ", ", ")"))
        None
      else if user.returnType != UnitType() && user.returnType != BooleanType() then
        // Any other result could tell equivalent values apart, as no law is about the proof itself
        error(pos, s"The law ${user.id.asString} must return a Unit or a Boolean")
        None
      else
        val tpMap: Map[TypeParameter, Type] = (law.tparams.map(_.tp) zip user.tparams.map(_.tp)).toOrderedMap
        val lawParams = law.params.map(vd => vd.copy(tpe = typeOps.instantiateType(vd.tpe, tpMap)))
        def differ(tpe1: Type, tpe2: Type): Boolean = !isSubtypeOf(tpe1, tpe2) || !isSubtypeOf(tpe2, tpe1)
        (lawParams zip user.params)
          .find((l, u) => differ(typeOps.stripRefinements(l.tpe), typeOps.stripRefinements(u.tpe))) match
          case Some((l, u)) =>
            error(u.getPos, s"The parameter `${u.id.name}` of the law ${user.id.asString} must have type ${l.tpe.asString}")
            None
          case None =>
            val subst: Map[Variable, Expr] = (lawParams.map(_.toVariable) zip user.params.map(_.toVariable)).toOrderedMap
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

    val result: s.Symbols =
      val updated = MutableOrderedMap.empty[Identifier, FunDef]
      val laws = mutable.ListBuffer.empty[FunDef]
      roots.foreach { (root, eqv) => checkEqv(root, eqv) }
      if errors.isEmpty then roots.foreach { (root, eqv) =>
        val members = membersOf(root.id)
        // A member that is named as a law but proves none is a member like the others, with a law of its own
        val (candidates, others) = members.partition(fd => QuotientEncoding.isLawName(fd.id.name))
        val firstLaws = equivalenceLaws(root, eqv) ++ root.constructors.flatMap(constructorLaw(root, eqv, _)) ++
          others.flatMap(congruenceLaw(root, eqv, _))
        val proofs = firstLaws.flatMap(userLaw(root, _, candidates)).map(_.id).toOrderedSet
        val allLaws = firstLaws ++ candidates.filterNot(fd => proofs(fd.id)).flatMap(congruenceLaw(root, eqv, _))
        allLaws.foreach { law =>
          userLaw(root, law, candidates) match
            case Some(user) =>
              mergeLaw(law, updated.getOrElse(user.id, user)).foreach(merged => updated(user.id) = merged)
            case None => laws += law
        }
      }
      if errors.nonEmpty then
        errors.toSeq.sortBy(_._1).foreach { case (pos, msg) => context.reporter.error(pos, msg) }
        throw ExtractionFailed()
      symbols.withFunctions(updated.values.toSeq ++ laws.toSeq)


  /** Encodes the quotients `roots` of `symbols`, which has their laws. No law is about the members `withoutLaw`. */
  private class Encoding(val symbols: s.Symbols, roots: Seq[(ADTSort, Identifier)], withoutLaw: Set[Identifier]):
    import symbols.{*, given}

    given printerOptions: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    private case class Quotient(sort: ADTSort, eqv: Identifier, q: ADTSort, abs: Identifier, rep: Identifier)

    private val quotients: Map[Identifier, Quotient] = roots.map { case (sort, eqv) =>
      val tparams = sort.tparams.map(tpd => TypeParameterDef(tpd.tp.freshen).copiedFrom(tpd))
      val qid = FreshIdentifier(sort.id.name)
      val abs = FreshIdentifier("abs")
      val rep = FreshIdentifier("rep")
      val field = ValDef(rep, ADTType(sort.id, tparams.map(_.tp)).copiedFrom(sort)).copiedFrom(sort)
      // Inox's equivalence is of two representations: the `eqv` of the class
      val q = new ADTSort(qid, tparams, Seq(new ADTConstructor(abs, qid, Seq(field)).copiedFrom(sort)), Seq(IsQuotient(eqv)))
        .copiedFrom(sort)
      sort.id -> Quotient(sort, eqv, q, abs, rep)
    }.toOrderedMap

    private val errors = mutable.LinkedHashSet.empty[(inox.utils.Position, String)]
    private def error(pos: inox.utils.Position, msg: String): Unit = errors += ((pos, msg))

    private val boundaries = new Boundaries(symbols, roots.map(_._1))
    import boundaries.viewOf

    private def sortView(sort: Identifier): View = Some(sort).filter(quotients.contains)

    private def reaches(tpe: Type, qs: Set[Identifier]): Boolean =
      typeOps.exists { case ADTType(id, _) => qs(id); case _ => false }(tpe)

    private def name(q: Identifier): String = quotients(q).sort.id.asString

    /** Converts `e`, translated, whose type before the translation is `tpe`, from the side `from` to the side `to`.
     *  Only the occurrences of the quotients in `tpe` are converted (not those in the type arguments that
     *  instantiate the type parameters in `tpe`). */
    private def convert(e: Expr, tpe: Type, from: View, to: View, pos: inox.utils.Position, what: => String): Expr =
      val crossing = (from.toOrderedSet ++ to.toOrderedSet).filter(q => from != to)
      if crossing.isEmpty then e
      else typeOps.stripRefinements(tpe) match
        case ADTType(id, tps) if crossing(id) =>
          if tps.exists(reaches(_, crossing)) then
            error(pos, s"$what holds values of the quotient ${name(id)} in its type arguments, and crosses its boundary")
            e
          else if !tpe.isInstanceOf[ADTType] then
            error(pos, s"$what has a refined type of the quotient ${name(id)}, and crosses its boundary")
            e
          else
            val quot = quotients(id)
            val ttps = tps.map(new Translator(to).transform)
            if to == Some(id) then ADTSelector(e, quot.rep).setPos(pos)
            else ADT(quot.abs, ttps, Seq(e)).setPos(pos)
        case _ if reaches(tpe, crossing) =>
          error(pos, s"$what holds values of the quotient ${name(reachedIn(tpe, crossing))} in a " +
            s"${tpe.asString}, and crosses its boundary")
          e
        case _ => e

    private def reachedIn(tpe: Type, qs: Set[Identifier]): Identifier =
      typeOps.collect[Identifier] { case ADTType(id, _) if qs(id) => OrderedSet(id); case _ => OrderedSet() }(tpe).head

    /** Translates the types and the expressions of a function on the side `view`. */
    class Translator(view: View, override val s: self.s.type = self.s, override val t: self.s.type = self.s)
        extends stainless.transformers.TreeTransformer:
      private def inside(id: Identifier): Boolean = view == Some(id)

      override def transform(tpe: Type): Type = super.transform(tpe) match
        case ADTType(id, tps) if quotients.contains(id) && !inside(id) => ADTType(quotients(id).q.id, tps).copiedFrom(tpe)
        case other => other

      private def checkInside(e: Expr): Unit = view.foreach { q =>
        def reachesQ(tpe: Type) = reaches(tpe, OrderedSet(q))
        e match
          case Equals(a, _) if reachesQ(a.getType) =>
            error(e.getPos, s"Values of the quotient ${name(q)} cannot be compared with `==` inside its own " +
              "definition, as `==` calls `eqv`: call `eqv` instead")
          case _ => e.getType match
            case SetType(b) if reachesQ(b) => error(e.getPos, s"Sets of values of the quotient ${name(q)} cannot be used inside its own definition")
            case BagType(b) if reachesQ(b) => error(e.getPos, s"Bags of values of the quotient ${name(q)} cannot be used inside its own definition")
            case MapType(k, _) if reachesQ(k) => error(e.getPos, s"Maps with keys of the quotient ${name(q)} cannot be used inside its own definition")
            case _ =>
      }

      override def transform(e: Expr): Expr =
        checkInside(e)
        e match
          case FunctionInvocation(id, tps, args) =>
            val fd = getFunction(id)
            val callee = viewOf(id)
            if callee == view then super.transform(e)
            else if withoutLaw(id) then
              // the default arguments of a `copy` only come with a call of it
              if !id.name.startsWith("copy$default$") then
                error(e.getPos, s"The member `${id.name}` of a quotient cannot be called outside of its definition, " +
                  "as its result may depend on the fields of the quotient")
              super.transform(e)
            else
              val tpMap = (fd.tparams.map(_.tp) zip tps).toOrderedMap
              val newArgs = (fd.params zip args).map { (vd, arg) =>
                convert(transform(arg), typeOps.instantiateType(vd.tpe, tpMap), view, callee, arg.getPos,
                  s"The argument `${vd.id.name}` of ${id.asString}")
              }
              val calleeTps = tps.map(new Translator(callee).transform)
              val call = FunctionInvocation(id, calleeTps, newArgs).copiedFrom(e)
              convert(call, typeOps.instantiateType(fd.returnType, tpMap), callee, view, e.getPos,
                s"The result of ${id.asString}")

          case ADT(id, tps, args) =>
            val cons = getConstructor(id)
            val consView = sortView(cons.sort)
            val newArgs = (cons.fields zip args).map { (vd, arg) =>
              convert(transform(arg), vd.tpe, view, consView, arg.getPos, s"The field `${vd.id.name}` of ${id.asString}")
            }
            val adt = ADT(id, tps.map(transform), newArgs).copiedFrom(e)
            convert(adt, ADTType(cons.sort, tps), consView, view, e.getPos, s"The construction of ${id.asString}")

          case ADTSelector(adt, sel) =>
            adt.getType match
              case ADTType(sid, _) if quotients.contains(sid) && !inside(sid) =>
                error(e.getPos, s"The field `${sel.name}` of the quotient ${name(sid)} cannot be selected outside of its definition")
                super.transform(e)
              case ADTType(sid, _) =>
                val field = getSort(sid).constructors.flatMap(_.fields).find(_.id == sel).get
                convert(ADTSelector(transform(adt), sel).copiedFrom(e), field.tpe, sortView(sid), view, e.getPos,
                  s"The field `${sel.name}`")
              case _ => super.transform(e)

          case IsConstructor(adt, cid) if quotients.contains(getConstructor(cid).sort) && !inside(getConstructor(cid).sort) =>
            val sid = getConstructor(cid).sort
            if getSort(sid).constructors.size > 1 then
              error(e.getPos, s"The cases of the quotient ${name(sid)} cannot be tested outside of its definition")
              super.transform(e)
            else BooleanLiteral(true).copiedFrom(e)

          case _ => super.transform(e)

      override def transform(pat: Pattern): Pattern = pat match
        case ADTPattern(binder, id, tps, subs) =>
          val cons = getConstructor(id)
          if quotients.contains(cons.sort) && !inside(cons.sort) then
            error(pat.getPos, s"The quotient ${name(cons.sort)} cannot be matched outside of its definition")
          else
            val consView = sortView(cons.sort)
            val crossing = (view.toOrderedSet ++ consView.toOrderedSet).filter(_ => view != consView)
            (cons.fields zip subs).foreach {
              case (_, WildcardPattern(None)) =>
              case (vd, sub) if reaches(vd.tpe, crossing) =>
                error(sub.getPos, s"The field `${vd.id.name}` of ${id.asString} holds values of the quotient " +
                  s"${name(reachedIn(vd.tpe, crossing))} and crosses its boundary: it can only be matched with `_`")
              case _ =>
            }
          super.transform(pat)

        case UnapplyPattern(_, _, id, _, _) if viewOf(id) != view =>
          val fd = getFunction(id)
          val crossing = (view.toOrderedSet ++ viewOf(id).toOrderedSet)
          if (fd.params.map(_.tpe) :+ fd.returnType).exists(reaches(_, crossing)) then
            error(pat.getPos, s"The extractor ${id.asString} cannot be used across the boundary of a quotient")
          super.transform(pat)

        case _ => super.transform(pat)

    lazy val result: s.Symbols =
      val functions = symbols.functions.values.toSeq.map(fd => new Translator(viewOf(fd.id)).transform(fd))
      val sorts = symbols.sorts.values.toSeq.map { sort =>
        val translated = new Translator(sortView(sort.id)).transform(sort)
        translated.copy(flags = translated.flags.filterNot { case QuotientClass(_) => true; case _ => false })
          .copiedFrom(sort)
      } ++ quotients.values.map(_.q)
      if errors.nonEmpty then
        errors.toSeq.sortBy(_._1).foreach { case (pos, msg) => context.reporter.error(pos, msg) }
        throw ExtractionFailed()
      NoSymbols.withFunctions(functions).withSorts(sorts)

object QuotientEncoding:
  /** The names of the laws, which the user may define to prove them. */
  def isLawName(name: String): Boolean =
    name == "eqvReflexive" || name == "eqvSymmetric" || name == "eqvTransitive" || name.startsWith("congruence_")

  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends QuotientEncoding(s)(t)
    new Impl(tr, tr)
