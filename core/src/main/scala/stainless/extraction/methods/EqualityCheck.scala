/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import scala.collection.mutable

import inox.collections.*
import inox.utils.{NoPosition, Position}

/** Rejects equalities whose runtime semantics are not modelled by Stainless.
 *
 *  On the JVM, `==` between two values of static type `Any` compares boxed
 *  numbers by value across numeric types, and compares boxed floating-point
 *  numbers with IEEE semantics:
 *
 *  ```
 *  val a: Any = (5: Byte)
 *  val b: Any = 5
 *  a == b // true on the JVM
 *  ```
 *
 *  The type encoding gives `Any` a structural equality in which values of
 *  different types are never equal, so it would prove `a != b`. This phase
 *  rejects the programs in which an equality may compare values of type `Any`.
 *
 *  Every type parameter and abstract type member is an equality type unless it
 *  is annotated `@noeq`: values of an equality type can be compared with `==`,
 *  and in exchange it can only be instantiated with types on which `==` is
 *  sound, which are the types that do not reach `Any` or a `@noeq` type
 *  parameter, member or class, directly or through tuple components,
 *  collection elements or the type arguments of a class type. A class is a
 *  `@noeq` type if it has the `NoEq` flag: the user sets it with `@noeq`, and
 *  [[NoEqPropagation]], which runs just before this phase, sets it on the
 *  classes whose fields or parents are `@noeq`, so this phase does not
 *  look into the fields and parents of classes. The rules are:
 *
 *    - `==`, literal patterns, the elements of `Set` and `Bag` and the keys of
 *      `Map` cannot involve a type that reaches `Any` or a `@noeq` type
 *      parameter, member or class;
 *    - the type argument passed for an equality type parameter, in a call, in a
 *      class type or in the parents of a class, cannot reach `Any` or a `@noeq`
 *      type parameter, member or class;
 *    - an abstract type member that is an equality type cannot be defined as
 *      such a type in a subclass;
 *    - a method overriding a method with a `@noeq` type parameter must annotate
 *      the parameter `@noeq` as well, as it may be called at that type.
 *    - a `@noeq` class cannot extend a class that is not `@noeq`: the values of
 *      the parent may be instances of the class, and they can be compared. The
 *      parent must be annotated `@noeq`, which all its descendants inherit.
 *    - the result and the mutable arguments of the call in `sameAs(f(args))`
 *      cannot involve such a type either: `sameAs` is lowered to equalities on
 *      them by [[imperative.SameAsLowering]], after this phase.
 *
 *  Two more equalities are rejected for the same reason, a disagreement with
 *  the JVM (https://github.com/epfl-lara/stainless/issues/1483): the values of
 *  a class that is not a case class are compared by reference on the JVM, so
 *  [[NoEqPropagation]] makes such a class `@noeq`, and the same goes for a
 *  class that overrides `equals` or inherits an override, which the JVM calls
 *  for `==`. [[UserEquality]] has already replaced the `==` on the values of
 *  such a class by calls to `equals`, so the equalities rejected here are the
 *  ones that would compare them structurally. A class that holds an
 *  identity (see [[xlang.OuterIdentities]]) is exempt from the first rule, as
 *  its structural equality compares the identities, and so are the
 *  comparisons that this phase generates to test outer instances.
 *
 *  `Float` and `Double` are treated like `Any` as well
 *  (https://github.com/epfl-lara/stainless/issues/2002). A `==` between two
 *  floats is extracted as `FPEquals`, the IEEE comparison, but every other
 *  equality that reaches a float is a structural one, for which NaN equals NaN
 *  and `0.0` differs from `-0.0`. On the JVM, such an equality compares boxed
 *  floats: `0.0` equals `-0.0`, and a boxed NaN equals itself but no other
 *  boxed NaN, so the result is not even a function of the values. A float
 *  literal pattern is rejected too: the JVM matches it with the IEEE
 *  comparison, while the pattern is structural for Stainless. An `Equals`
 *  between two floats is left alone: the frontend only produces it for
 *  `equiv`, where the structural comparison is intended.
 *
 *  Arrays are treated like `Any` too, with no exception: the JVM compares them
 *  by reference (also as fields of a case class), while Stainless compares
 *  their elements. So `Array`, `Float` and `Double` behave as if they were
 *  annotated `@noeq`.
 *
 *  This mirrors how `@mutable` lets a type parameter be instantiated with
 *  mutable types, and as `Any` is also a mutable type for Stainless, a type
 *  parameter needs both annotations to be instantiated with `Any`. Wildcard
 *  type arguments (`C[?]`) are accepted: no value of such a type can be named,
 *  so the values compared inside `C` are the ones of the concrete type argument
 *  used to build the object, which is checked where it occurs.
 *
 *  The phase runs before [[Laws]] and [[MethodLifting]], while classes still
 *  own their methods and type arguments are the ones written by the user. All
 *  errors are reported and [[ExtractionFailed]] is thrown if there is at least
 *  one.
 *
 *  Implementation: [[NoEqTypes]], shared with [[NoEqPropagation]], lists the
 *  leaf types that structural equality on a type visits (`reach`) and tells
 *  whether a type is a `@noeq` type (`noEqReason`). `unsafe` describes the
 *  first leaf that is a `@noeq` type, if any, and `classReasons` finds again
 *  why each `@noeq` class is one, for the errors. The traverser applies
 *  `unsafe` to the type of each `==` and literal
 *  pattern (`comparedType`, the least upper bound with pairwise type
 *  arguments), to the element and key types of collections, and to the
 *  arguments passed for equality type parameters at each call (`instantiation`)
 *  and in each class type (`occurrence`). `checkMembers` checks the definitions
 *  of the abstract type members against the members that they define, and
 *  `checkOverrides` compares the annotations of overriding methods.
 *
 *  @see
 *    https://github.com/epfl-lara/stainless/issues/1821
 *  @see
 *    https://github.com/epfl-lara/stainless/issues/1483
 */
class EqualityCheck(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    new Checker(symbols).check()
    (stripNoEq(symbols), ExtractionSummary.NoSummary)

  /** Removes the `@noeq` annotations (of type parameters, type members and
   *  classes) and the [[IsPlainClass]] and [[OverridesEquals]] flags, which have no meaning after this
   *  phase.
   */
  private def stripNoEq(symbols: s.Symbols): t.Symbols =
    val stripper = new self.s.ConcreteOOSelfTreeTransformer(self.s, self.s):
      override def transform(tpe: self.s.Type): self.s.Type = tpe match
        case tp @ self.s.TypeParameter(id, flags) if flags contains NoEq =>
          self.s.TypeParameter(id, flags.filterNot(_ == NoEq).map(transform)).copiedFrom(tp)
        case _ => super.transform(tpe)

      override def transform(td: self.s.TypeDef): self.s.TypeDef =
        val ntd = super.transform(td)
        new self.s.TypeDef(ntd.id, ntd.tparams, ntd.rhs, ntd.flags.filterNot(_ == NoEq)).copiedFrom(td)

      override def transform(cd: self.s.ClassDef): self.s.ClassDef =
        val ncd = super.transform(cd)
        new self.s.ClassDef(ncd.id, ncd.tparams, ncd.parents, ncd.fields, ncd.flags.filterNot(f => f == IsPlainClass || f == OverridesEquals || f == NoEq))
          .copiedFrom(cd)

    t.NoSymbols
      // The invariant of a class carries the annotations of the class
      .withFunctions(symbols.functions.values.toSeq.map { fd =>
        val nfd = stripper.transform(fd)
        if nfd.flags contains NoEq then nfd.copy(flags = nfd.flags.filterNot(_ == NoEq)).copiedFrom(fd) else nfd
      })
      .withSorts(symbols.sorts.values.toSeq.map(stripper.transform))
      .withClasses(symbols.classes.values.toSeq.map(stripper.transform))
      .withTypeDefs(symbols.typeDefs.values.toSeq.map(stripper.transform))

  private class Checker(override val symbols: s.Symbols) extends NoEqTypes:
    override val trees: self.s.type = self.s
    import symbols.{*, given}

    override given printerOptions: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    private val localFunDefs: Seq[LocalFunDef] = symbols.functions.values.toSeq.flatMap { fd =>
      exprOps.collect[LocalFunDef] {
        case LetRec(fds, _) => fds.toOrderedSet
        case _ => OrderedSet.empty
      }(fd.fullBody)
    }

    /** The type parameters declared by each function, local functions included.
     */
    private val funTypeParams: Map[Identifier, Seq[TypeParameter]] =
      symbols.functions.values.map(fd => fd.id -> fd.typeArgs).toOrderedMap ++
        localFunDefs.map(lfd => lfd.id -> lfd.tparams.map(_.tp))

    private val errors = mutable.LinkedHashSet.empty[(Position, String)]

    /** The position of the nearest definition or expression around the tree
     *  being traversed, for errors on trees without a position.
     */
    private var currentPos: Position = NoPosition

    private def at[A](pos: Position)(body: => A): A =
      val savedPos = currentPos
      currentPos = pos
      try body
      finally currentPos = savedPos

    private def report(site: Tree, msg: String): Unit =
      val pos = if site.getPos != NoPosition then site.getPos else currentPos
      errors += ((pos, msg))

    private val refEquals: Flag = Annotation(xlang.OuterIdentities.refEqualsAnnotation, Seq.empty)

    /* ====================================
     *        WHY CLASSES ARE @noeq
     * ==================================== */

    /** Why each `@noeq` class is one, for the errors. [[NoEqPropagation]] only sets the flag, so the reasons are
     *  found again in the same order: first the classes that are not case classes and the ones with a field that
     *  reaches another `@noeq` type, then the classes whose fields or parents are explained, until no more
     *  class is. A class left unexplained is `@noeq` because the user annotated it.
     */
    private lazy val classReasons: Map[Identifier, String] =
      val reasons = MutableOrderedMap.empty[Identifier, String]
      val noEqClasses = symbols.classes.values.toSeq.filter(cd => isNoEq(cd.flags)).sortBy(cd => (cd.getPos, cd.id.name))
      val known: ClassType => Option[String] = ct => reasons.get(ct.id)

      def reasonOf(cd: ClassDef): Option[String] =
        val name = s"`${cd.id.name}`"
        if equalsOwner(cd.typed).isDefined then
          val owner = equalsOwner(cd.typed).get
          val overrides =
            if owner.id == cd.id then s"$name overrides `equals`"
            else s"$name inherits the `equals` of `${owner.id.name}`"
          Some(s"$overrides, which the JVM calls for `==`, while Stainless compares values structurally (call `equals` instead)")
        else if isPlain(cd.typed) then
          Some(s"$name is not a case class, so its values are compared by reference on the JVM")
        else
          val byField = cd.fields.view.flatMap(vd => fieldReason(cd, vd, known))
          val byParent = cd.parents.view.flatMap { ct =>
            reasons.get(ct.id).map(why => s"$name extends `${ct.id.name}`, and $why")
          }
          (byField ++ byParent).headOption

      // The classes that are `@noeq` for a reason that does not involve other classes, then the ones explained by
      // them, until no more class is
      def explain(): Unit =
        var changed = true
        while changed do
          changed = false
          noEqClasses.filterNot(cd => reasons.contains(cd.id)).foreach { cd =>
            reasonOf(cd).foreach { why =>
              reasons(cd.id) = why
              changed = true
            }
          }

      // A class left unexplained that has no `@noeq` field or parent was annotated by the user, and so may
      // explain others. If each one has some, they form a cycle, of which at least the first one was annotated.
      val flagged: ClassType => Option[String] = ct => Option.when(noEqClasses.exists(_.id == ct.id))("")
      explain()
      while noEqClasses.exists(cd => !reasons.contains(cd.id)) do
        val left = noEqClasses.filterNot(cd => reasons.contains(cd.id))
        val annotated = left.filterNot { cd =>
          cd.fields.exists(vd => fieldReason(cd, vd, flagged).isDefined) ||
            cd.parents.exists(ct => noEqClasses.exists(_.id == ct.id))
        }
        (if annotated.nonEmpty then annotated else left.take(1)).foreach { cd =>
          reasons(cd.id) = s"the class `${cd.id.name}` is annotated `@noeq`"
        }
        explain()
      reasons.toOrderedMap

    /** Why `==` on values of type `tpe` is not supported, if it is not: the first `@noeq` type reached. */
    private def unsafe(tpe: Type): Option[String] = unsafe(tpe, ct => classReasons.get(ct.id))

    /* ====================================
     *            TRAVERSAL
     * ==================================== */

    private def widen(tpe: Type): Type = tpe match
      case tp: TypeParameter => widen(tp.upperBound)
      case ta: TypeApply => widen(ta.upperBound)
      case _ => tpe

    /** Checks the type arguments `tps` passed for the type parameters `tparams`
     *  of `id`.
     */
    private def arguments(id: Identifier, tparams: Seq[TypeParameter], tps: Seq[Type], site: Tree, use: String): Unit =
      (tparams zip tps).foreach { case (tp, arg) =>
        if !isNoEq(tp.flags) then
          arg match
            case TypeBounds(_, _, _) => ()
            case _ => unsafe(arg).foreach { why =>
                report(
                  site,
                  s"Cannot $use: $why, and the type parameter `${tp.id.name}` of `${id.name}` is not annotated `@noeq`"
                )
              }
      }

    /** Checks the type arguments of a call to `id`. */
    private def instantiation(id: Identifier, tps: Seq[Type], site: Tree): Unit =
      funTypeParams.get(id).foreach { tparams =>
        arguments(
          id,
          tparams,
          tps,
          site,
          s"call `${id.name}` with the type argument${if tps.size > 1 then "s" else ""} ${tps.map(tp => s"`${tp.asString}`").mkString(", ")}"
        )
      }

    /** Checks a type occurring in the program. */
    private def occurrence(tpe: Type): Unit = tpe match
      case ct @ ClassType(id, tps) =>
        ct.lookupClass.foreach(tcd => arguments(id, tcd.cd.typeArgs, tps, ct, s"use the type `${ct.asString}`"))
      case SetType(base) => collection(tpe, "Set", base, "elements")
      case BagType(base) => collection(tpe, "Bag", base, "elements")
      case MapType(from, _) => collection(tpe, "Map", from, "keys")
      case MutableMapType(from, _) => collection(tpe, "MutableMap", from, "keys")
      case _ => ()

    /** Checks the type `key` of the elements or keys of a collection. */
    private def collection(site: Tree, kind: String, key: Type, what: String): Unit =
      unsafe(key).foreach { why =>
        report(
          site,
          s"Cannot use a `$kind` with $what of type `${key.asString}`: $what are compared with `==`, and $why"
        )
      }

    /** The type at which values of types `t1` and `t2` are compared. This is
     *  their least upper bound, except that the type arguments of a common
     *  class are compared pairwise even where the class is invariant
     *  (`List[IntCell] == List[AnyHeapRef]` compares `IntCell` and `AnyHeapRef`
     *  values, not values of type `Any`).
     */
    private def comparedType(t1: Type, t2: Type): Type = leastUpperBound(t1, t2) match
      case AnyType() => (t1, t2) match
          case (ct1: ClassType, ct2: ClassType) =>
            val common =
              for
                tcd1 <- ct1.lookupClass.toSeq
                tcd2 <- ct2.lookupClass.toSeq
                a1 <- tcd1 +: tcd1.ancestors
                a2 <- (tcd2 +: tcd2.ancestors).find(_.id == a1.id).toSeq
              yield ClassType(a1.id, (a1.tps zip a2.tps).map(comparedType))
            common.headOption.getOrElse(AnyType())
          case (ADTType(id1, tps1), ADTType(id2, tps2)) if id1 == id2 && tps1.size == tps2.size =>
            ADTType(id1, (tps1 zip tps2).map(comparedType))
          case (SetType(b1), SetType(b2)) => SetType(comparedType(b1, b2))
          case (BagType(b1), BagType(b2)) => BagType(comparedType(b1, b2))
          case (MapType(k1, v1), MapType(k2, v2)) => MapType(comparedType(k1, k2), comparedType(v1, v2))
          case _ => AnyType()
      case lub => lub

    /** Why values of types `t1` and `t2`, compared at the type `lub`, cannot be compared, if they cannot. When
     *  the types are unrelated, `Any` is not written in the program, so the error tells where it comes from.
     */
    private def unsafe(lub: Type, t1: Type, t2: Type): Option[String] =
      if lub == AnyType() && t1 != AnyType() && t2 != AnyType() then
        Some(
          "the types are unrelated, so the values are compared as if they were both cast to `Any`, and Stainless " +
            "does not model how the JVM compares such values (convert one of the operands first)"
        )
      else unsafe(lub)

    private def equality(lhs: Expr, rhs: Expr, site: Expr): Unit =
      val (lt, rt) = (lhs.getType, rhs.getType)
      val lub = comparedType(lt, rt)
      // The frontend extracts a `==` between two floats as `FPEquals`, the IEEE comparison, so an `Equals` whose
      // operands are floats comes from `x.equiv(y)`, which compares them structurally on purpose: it is not checked
      if lub != Untyped && !lub.isInstanceOf[FPType] then
        val types = if lt == rt then s"values of type `${lt.asString}`"
        else s"values of type `${lt.asString}` and `${rt.asString}`"
        unsafe(lub, lt, rt).foreach(why => report(site, s"Cannot compare $types with `==`: $why"))
        // The type at which the values are compared is not written in the program when it differs from both
        // operand types (`List[Any]` for `List[Int]` and `List[Byte]`): its type arguments must respect the
        // `@noeq` annotations, as those of the types written in the program do
        if lub != lt && lub != rt then
          def classTypes(tpe: Type): Seq[ClassType] = tpe match
            case ct @ ClassType(_, tps) => ct +: tps.flatMap(classTypes)
            case NAryType(tps, _) => tps.flatMap(classTypes)
          classTypes(lub).foreach { ct =>
            ct.lookupClass.foreach { tcd =>
              arguments(ct.id, tcd.cd.typeArgs, ct.tps, site,
                s"compare $types with `==`, which compares them as values of type `${lub.asString}`")
            }
          }

    /** Checks the equalities that `sameAs(call)` stands for. [[imperative.SameAsLowering]] only generates them
     *  after this phase has removed the `@noeq` annotations: the result of the observationally equivalent function
     *  is compared with the result of `call`, and so are the final states of the mutable arguments of `call`, which
     *  are parameters of the function.
     */
    private def sameAs(call: Expr, site: Expr): Unit =
      def compared(what: String, tpe: Type, where: Tree): Unit =
        unsafe(tpe).foreach { why =>
          report(where, s"Cannot use `sameAs`: it compares $what, of type `${tpe.asString}`, with `==`: $why")
        }
      compared("the results", call.getType, site)
      call match
        case FunctionInvocation(_, _, args) =>
          args.filter(arg => isMutableType(arg.getType)).foreach { arg =>
            compared(s"the final states of the mutable argument `${arg.asString}`", arg.getType, arg)
          }
        case _ => ()

    private object traverser extends s.ConcreteOOSelfTreeTraverser:
      override def traverse(e: Expr): Unit =
        if e.getPos == NoPosition then check(e) else at(e.getPos)(check(e))

      private def check(e: Expr): Unit = e match
        case Equals(lhs, rhs) =>
          equality(lhs, rhs, e)
          super.traverse(e)

        case SameAs(call) =>
          sameAs(call, e)
          super.traverse(e)

        case MatchExpr(scrut, cases) =>
          traverse(scrut)
          cases.foreach { case mc @ MatchCase(pat, guard, rhs) =>
            traversePattern(pat, scrut.getType, if mc.getPos != NoPosition then mc else e)
            guard.foreach(traverse)
            traverse(rhs)
          }

        case FunInvocation(id, tps, _, _) =>
          instantiation(id, tps, e)
          super.traverse(e)

        case MethodInvocation(_, id, tps, _) =>
          instantiation(id, tps, e)
          super.traverse(e)

        // Reference equality on outer instances, lowered by `xlang.OuterIdentities` to a comparison of the
        // instances and of their identities: only its operands are checked
        case Annotated(cmp, flags) if flags contains refEquals =>
          def operands(e: Expr): Seq[Expr] = e match
            case And(es) => es.flatMap(operands)
            case Equals(lhs, rhs) => Seq(lhs, rhs)
            case _ => Seq(e)
          operands(cmp).foreach(traverse)

        // The element type of a collection literal is only found in the literal
        case FiniteSet(_, base) =>
          collection(e, "Set", base, "elements")
          super.traverse(e)

        case FiniteBag(_, base) =>
          collection(e, "Bag", base, "elements")
          super.traverse(e)

        case FiniteMap(_, _, keyType, _) =>
          collection(e, "Map", keyType, "keys")
          super.traverse(e)

        case MutableMapWithDefault(from, _, _) =>
          collection(e, "MutableMap", from, "keys")
          super.traverse(e)

        case _ => super.traverse(e)

      override def traverse(tpe: Type): Unit =
        occurrence(tpe)
        super.traverse(tpe)

      /** Traverses a pattern matched against a value of type `in`; `fallback`
       *  gives the position of errors on patterns without a position.
       */
      def traversePattern(pat: Pattern, in: Type, fallback: Tree): Unit =
        pat.binder.foreach(traverse)
        val site = if pat.getPos != NoPosition then pat else fallback
        pat match
          case WildcardPattern(_) => ()

          case LiteralPattern(_, lit) =>
            val lub = comparedType(lit.getType, in)
            if lub != Untyped then
              unsafe(lub, lit.getType, in).foreach { why =>
                report(
                  site,
                  s"Cannot match a value of type `${in.asString}` against the literal `${lit.asString}` of type `${lit.getType.asString}`: $why"
                )
              }

          case InstanceOfPattern(_, tpe) => traverse(tpe)

          case ClassPattern(_, ct, subs) =>
            traverse(ct)
            ct.lookupClass.foreach { tcd =>
              (subs zip tcd.fields).foreach { case (sub, vd) => traversePattern(sub, vd.getType, site) }
            }

          case ADTPattern(_, id, tps, subs) =>
            tps.foreach(traverse)
            lookupConstructor(id).foreach { cons =>
              (subs zip cons.typed(tps).fields).foreach { case (sub, vd) => traversePattern(sub, vd.getType, site) }
            }

          case TuplePattern(_, subs) => widen(in.getType) match
              case TupleType(tps) if tps.size == subs.size =>
                (subs zip tps).foreach { case (sub, tpe) => traversePattern(sub, tpe, site) }
              case _ =>
                subs.foreach(sub => traversePattern(sub, patternInType(sub), site))

          case AlternativePattern(_, subs) => subs.foreach(traversePattern(_, in, site))

          case RefinementPattern(sub, pred) =>
            traverse(pred)
            traversePattern(sub, in, site)

          case up @ UnapplyPattern(_, recs, id, tps, subs) =>
            recs.foreach(traverse)
            tps.foreach(traverse)
            instantiation(id, tps, site)
            (subs zip up.subTypes(in)).foreach { case (sub, tpe) => traversePattern(sub, tpe, site) }

    /* ====================================
     *       TYPE MEMBERS AND OVERRIDES
     * ==================================== */

    private def ordered[A <: Tree](defs: Iterable[A], name: A => String): Seq[A] =
      defs.toSeq.sortBy(d => (d.getPos, name(d)))

    private val functions = ordered(symbols.functions.values, (fd: FunDef) => fd.id.name)
    private val classes = ordered(symbols.classes.values, (cd: ClassDef) => cd.id.name)
    private val typeDefs = ordered(symbols.typeDefs.values, (td: TypeDef) => td.id.name)

    /** The first method overridden by each method, if any. */
    private val overridden: Map[Identifier, FunDef] = functions.flatMap { fd =>
      fd.id match
        case sid: stainless.ast.SymbolIdentifier if fd.isMethod =>
          firstSuperMethod(sid).flatMap(lookupFunction).map(fd.id -> _)
        case _ => None
    }.toOrderedMap

    /** The type members of the ancestors that the type member `td` overrides or defines. */
    private def superMembers(td: TypeDef): Seq[TypeDef] = td.id match
      case sid: stainless.ast.SymbolIdentifier =>
        for
          cid <- td.flags.collectFirst { case IsTypeMemberOf(cid) => cid }.toSeq
          cd <- lookupClass(cid).toSeq
          ancestor <- cd.ancestors
          mid <- ancestor.cd.typeMembers
          if mid.symbol == sid.symbol
          std <- lookupTypeDef(mid).toSeq
        yield std
      case _ => Seq.empty

    /** Checks the definitions of the abstract type members that are equality
     *  types: a type member cannot be defined as a `@noeq` type if one of the
     *  abstract members that it defines, in any ancestor, is an equality type,
     *  as the methods of that ancestor may compare its values.
     */
    private def checkMembers(): Unit = typeDefs.filterNot(_.isAbstract).foreach { td =>
      superMembers(td).find(std => std.isAbstract && !isNoEq(std.flags)).foreach { std =>
        unsafe(td.rhs).foreach { why =>
          report(
            td,
            s"Cannot define the type member `${std.id.name}` as `${typeName(td.rhs)}`: $why, and `${std.id.name}` is not annotated `@noeq`"
          )
        }
      }
    }

    /** Checks that the parents of the `@noeq` classes are `@noeq` as well: `@noeq` is inherited, and does not
     *  travel up the hierarchy, as the values of a class that is not `@noeq` can be compared, and may be
     *  instances of its descendants.
     */
    private def checkParents(): Unit = classes.filter(cd => isNoEq(cd.flags) && !isHeapRef(cd.typed)).foreach { cd =>
      cd.parents.foreach { ct =>
        if !ct.lookupClass.exists(tcd => isNoEq(tcd.cd.flags)) then
          val why = classReasons.getOrElse(cd.id, s"the class `${cd.id.name}` is annotated `@noeq`")
          report(
            cd,
            s"`${cd.id.name}` cannot extend `${ct.id.name}`: $why, and `${ct.id.name}` is not annotated `@noeq`"
          )
      }
    }

    /** Checks that a method overriding a method with a `@noeq` type parameter
     *  annotates it as well.
     */
    private def checkOverrides(): Unit = functions.foreach { fd =>
      overridden.get(fd.id).foreach { sfd =>
        (sfd.typeArgs zip fd.typeArgs).foreach { case (stp, tp) =>
          if isNoEq(stp.flags) && !isNoEq(tp.flags) then
            report(
              fd,
              s"The type parameter `${tp.id.name}` of `${fd.id.name}` must be annotated `@noeq`, as in the method it overrides"
            )
        }
      }
    }

    def check(): Unit =
      functions.foreach(fd => at(fd.getPos)(traverser.traverse(fd)))
      classes.foreach(cd => at(cd.getPos)(traverser.traverse(cd)))
      typeDefs.foreach(td => at(td.getPos)(traverser.traverse(td)))
      checkMembers()
      checkParents()
      checkOverrides()
      if errors.nonEmpty then
        errors.toSeq.sortBy(_._1).foreach { case (pos, msg) => context.reporter.error(pos, msg) }
        throw ExtractionFailed()

object EqualityCheck:
  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends EqualityCheck(s)(t)
    new Impl(tr, tr)
