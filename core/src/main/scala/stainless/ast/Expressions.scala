/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package ast

import inox.collections.*

trait Expressions extends inox.ast.Expressions with Types { self: Trees =>

  /** Stands for an undefined Expr, similar to `???` or `null`
    *
    * During code generation, it gets compiled to `null`, or the 0 of the
    * respective type for value types.
    */
  sealed case class NoTree(tpe: Type) extends Expr with Terminal {
    override def getTpe(stripRefinements: Boolean)(using Symbols): Type = tpe.getTpe(stripRefinements)
  }

  /** $encodingof `choose(...)` (returns a value satisfying the provided predicate)
    *
    * Chooses are encoded as uninterpreted calls (see [[solvers.InoxEncoder]]) when programs
    * are given to Inox, after they have been lifted into functions whose parameters are the
    * variables in their scope (see [[extraction.inlining.ChooseEncoder]]).
    */
  sealed case class Choose(res: ValDef, pred: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type =
      checkParamType(pred, BooleanType(), res.getTpe(stripRefinements))
  }


  /* Specifications */

  // Computational errors (unmatched case, taking min of an empty set, division by zero, etc.),
  // which correspond to the ``error[T](description)`` Stainless library function, are Inox's
  // [[inox.ast.Expressions.Error Error]] trees.


  /** Precondition of an [[Expressions.Expr]]. Corresponds to the Stainless keyword *require*
    *
    * @param pred The precondition formula inside ``require(...)``
    * @param body The body following the ``require(...)``
    */
  sealed case class Require(pred: Expr, body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      if (s.isSubtypeOf(pred.getType, BooleanType())) body.getTpe(stripRefinements)
      else Untyped
    }
  }

  /** Unchecked conditions *
    *
    * @param body
    */
  sealed case class Annotated(body: Expr, flags: Seq[Flag]) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = body.getTpe(stripRefinements)
  }

  /** Postcondition of an [[Expressions.Expr]]. Corresponds to the Stainless keyword *ensuring*
    *
    * @param body The body of the expression. It can contain at most one [[Expressions.Require]] sub-expression.
    * @param pred The predicate to satisfy. It should be a function whose argument's type can handle the type of the body
    */
  sealed case class Ensuring(body: Expr, pred: Lambda) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = pred.getType match {
      case FunctionType(Seq(bodyType), BooleanType()) if s.isSubtypeOf(body.getType, bodyType) =>
        body.getTpe(stripRefinements)
      case _ =>
        Untyped
    }

    /** Converts this ensuring clause to the body followed by an assert statement */
    def toAssert(using s: Symbols): Expr = {
      val res = ValDef(FreshIdentifier("res", true), getType)
      Let(res, body, Assert(
        s.application(pred, Seq(res.toVariable)),
        Some("Postcondition @" + this.getPos),
        res.toVariable
      ))
    }
  }

  /** Local assertions with customizable error message
    *
    * @param pred The predicate, first argument of `assert(..., ...)`
    * @param error An optional error string to display if the assert fails. Second argument of `assert(..., ...)`
    * @param body The expression following `assert(..., ...)`
    */
  sealed case class Assert(pred: Expr, error: Option[String], body: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      if (s.isSubtypeOf(pred.getType, BooleanType())) body.getTpe(stripRefinements)
      else Untyped
    }
  }


  /* Pattern-match expression */

  /** $encodingof `... match { ... }`
    *
    * '''cases''' should be nonempty.
    *
    * @param scrutinee Expression to the left of the '''match''' keyword
    * @param cases A sequence of cases to match `scrutinee` against
    */
  sealed case class MatchExpr(scrutinee: Expr, cases: Seq[MatchCase]) extends Expr with CachingTyped {
    require(cases.nonEmpty)

    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type =
      if (cases forall { case MatchCase(pat, guard, rhs) =>
        s.patternIsTyped(scrutinee.getType, pat) &&
        guard.forall(_.getType == BooleanType())
      }) {
        s.leastUpperBound(cases.map(_.rhs.getTpe(stripRefinements)))
      } else {
        Untyped
      }
  }

  /** $encodingof `case pattern [if optGuard] => rhs`
    *
    * @param pattern The pattern just to the right of the '''case''' keyword
    * @param optGuard An optional if-condition just to the left of the `=>`
    * @param rhs The expression to the right of `=>`
    * @see [[Expressions.MatchExpr]]
    */
  sealed case class MatchCase(pattern: Pattern, optGuard: Option[Expr], rhs: Expr) extends Tree

  /** $encodingof a pattern after a '''case''' keyword.
    *
    * @see [[Expressions.MatchCase]]
    */
  abstract class Pattern extends Tree {
    val subPatterns: Seq[Pattern]
    val binder: Option[ValDef]

    private def subBinders = subPatterns.flatMap(_.binders).toOrderedSet
    def binders: Set[ValDef] = subBinders ++ binder.toOrderedSet
  }

  /** Pattern encoding `case _ => `, or `case binder => ` if [[binder]] is present */
  sealed case class WildcardPattern(binder: Option[ValDef]) extends Pattern { // c @ _
    val subPatterns = Seq()
  }

  /** Pattern encoding `case binder @ id(subPatterns...) =>`
    *
    * If [[binder]] is empty, consider a wildcard `_` in its place.
    */
  sealed case class ADTPattern(binder: Option[ValDef], id: Identifier, tps: Seq[Type], subPatterns: Seq[Pattern]) extends Pattern

  /** Pattern encoding tuple pattern `case binder @ (subPatterns...) =>`
    *
    * If [[binder]] is empty, consider a wildcard `_` in its place.
    */
  sealed case class TuplePattern(binder: Option[ValDef], subPatterns: Seq[Pattern]) extends Pattern

  /** Pattern encoding like `case binder @ 0 => ...` or `case binder @ "Foo" => ...`
    *
    * If [[binder]] is empty, consider a wildcard `_` in its place.
    */
  sealed case class LiteralPattern[+T](binder: Option[ValDef], lit: Literal[T]) extends Pattern {
    val subPatterns = Seq()
  }

  /**
    * Pattern encoding like `case binder @ (subPattern1 | subPattern2 | ...) => ...`
    * 
    * If [[binder]] is empty, consider a wildcard `_` in its place.
    */
  sealed case class AlternativePattern(binder: Option[ValDef], subPatterns: Seq[Pattern]) extends Pattern


  sealed case class RefinementPattern(underlying: Pattern, pred: Lambda) extends Pattern {
    override val subPatterns: Seq[Pattern] = Seq(underlying)
    override val binder: Option[ValDef] = underlying.binder
  }

  protected def unapplyScrut(scrut: Expr, up: UnapplyPattern)(using s: Symbols): Expr = {
    FunctionInvocation(up.id, up.tps, up.recs :+ scrut)
  }

  protected def unapplyAccessor(unapplied: Expr, id: Identifier, up: UnapplyPattern)(using s: Symbols): Expr = {
    val fd = s.lookupFunction(id)
      .filter(_.params.size == 1)
      .getOrElse(throw extraction.MalformedStainlessCode(up, "Invalid unapply accessor"))
    val unapp = up.getFunction
    // The result type may depend on the parameters, such as the receiver of a lifted method
    val returnType = unapplied match {
      case FunctionInvocation(_, _, args) if args.size == unapp.params.size =>
        typeOps.replaceFromSymbols((unapp.params zip args).toOrderedMap, unapp.returnType)
      case _ => unapp.returnType
    }
    val tpMap = s.instantiation(fd.params.head.tpe, returnType.stripToplevelRefinement)
      .getOrElse(throw extraction.MalformedStainlessCode(up, "Unapply pattern failed type instantiation"))
    fd.typed(fd.typeArgs map tpMap).applied(Seq(unapplied))
  }

  /** A custom pattern defined through an object's `unapply` function */
  sealed case class UnapplyPattern(binder: Option[ValDef], recs: Seq[Expr], id: Identifier, tps: Seq[Type], subPatterns: Seq[Pattern]) extends Pattern {
    def getFunction(using s: Symbols): TypedFunDef = s.getFunction(id, tps)

    private def getIsEmpty(using s: Symbols): Identifier =
      getFunction.flags.collectFirst { case IsUnapply(isEmpty, _) => isEmpty }
        .getOrElse(throw extraction.MalformedStainlessCode(this, "Unapply pattern on non-unapply method (isEmpty)"))

    private def getGet(using s: Symbols): Identifier =
      getFunction.flags.collectFirst { case IsUnapply(_, get) => get }
        .getOrElse(throw extraction.MalformedStainlessCode(this, "Unapply pattern on non-unapply method (get)"))

    def isEmptyUnapplied(unapp: Expr)(using s: Symbols): Expr = unapplyAccessor(unapp, getIsEmpty, this).copiedFrom(this)
    def getUnapplied(unapp: Expr)(using s: Symbols): Expr = unapplyAccessor(unapp, getGet, this).copiedFrom(this)

    def isEmpty(scrut: Expr)(using s: Symbols): Expr =
      isEmptyUnapplied(unapplyScrut(scrut, this).copiedFrom(this))

    def get(scrut: Expr)(using s: Symbols): Expr =
      getUnapplied(unapplyScrut(scrut, this).copiedFrom(this))

    def subTypes(in: Type)(using s: Symbols): Seq[Type] = {
      val unapp = getFunction
      // The result type may depend on the receivers, such as the instance of a lifted method
      val returnType =
        if (recs.size == unapp.params.size - 1) typeOps.replaceFromSymbols((unapp.params.init zip recs).toOrderedMap, unapp.returnType)
        else unapp.returnType
      unwrapTupleType(s.unapplyAccessorResultType(getGet, returnType).get, subPatterns.size)
    }
  }

  /** Symbolic I/O examples as a match/case.
    * $encodingof `out == (in match { cases; case _ => out })`
    *
    * [[cases]] should be nonempty. If you are not sure about this, you should use [[ast.Constructors#passes]] instead.
    *
    * @param in The input expression
    * @param out The output expression
    * @param cases The cases to compare against
    */
  case class Passes(in: Expr, out: Expr, cases: Seq[MatchCase]) extends Expr with CachingTyped {
    require(cases.nonEmpty)

    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols) = {
      if (in.getType == Untyped || out.getType == Untyped) Untyped
      else if (s.leastUpperBound(cases.map(_.rhs.getType)) == Untyped) Untyped
      else BooleanType()
    }

    /** Transforms the set of I/O examples to a constraint equality. */
    def asConstraint: Expr = {
      val defaultCase = MatchCase(WildcardPattern(None), None, out).copiedFrom(this)
      Equals(out, MatchExpr(in, cases :+ defaultCase).copiedFrom(this)).copiedFrom(this)
    }
  }

  /* Shifts with the JVM semantics */

  /** A shift on `Int`s or `Long`s as the JVM computes it: the amount is taken modulo the width
    * (`1 << 33 == 2`, `1 << -1 == Int.MinValue`).
    *
    * The bit-vector shifts of inox ([[BVShiftLeft]], [[BVAShiftRight]] and [[BVLShiftRight]]) follow
    * SMT-LIB instead: the amount is read as an unsigned value, and shifting by the width or more gives
    * 0, or copies of the sign bit for `>>`. Both agree when the amount is at least 0 and less than the
    * width.
    */
  sealed abstract class JVMShift extends Expr with CachingTyped {
    val lhs: Expr
    val rhs: Expr

    /** The bit-vector shift of `lhs` by `amount` that corresponds to this shift. */
    def bvShift(lhs: Expr, amount: Expr): Expr

    /** The bit-vector shift equivalent to this shift: by the amount modulo the width. */
    def masked(using Symbols): Expr = lhs.getType match {
      case BVType(_, size) =>
        val mask = BVLiteral(true, size - 1, size).copiedFrom(rhs)
        bvShift(lhs, BVAnd(rhs, mask).copiedFrom(rhs)).copiedFrom(this)
      case _ => bvShift(lhs, rhs).copiedFrom(this)
    }

    override protected def computeTpe(stripRefinements: Boolean)(using Symbols): Type = getBVType(lhs, rhs) match {
      case tpe @ BVType(true, 32 | 64) => tpe
      case _ => Untyped
    }
  }

  /** $encodingof `... << ...` on `Int`s and `Long`s */
  sealed case class JVMShiftLeft(lhs: Expr, rhs: Expr) extends JVMShift {
    override def bvShift(lhs: Expr, amount: Expr): Expr = BVShiftLeft(lhs, amount)
  }

  /** $encodingof `... >> ...` on `Int`s and `Long`s (arithmetic shift, sign-preserving) */
  sealed case class JVMAShiftRight(lhs: Expr, rhs: Expr) extends JVMShift {
    override def bvShift(lhs: Expr, amount: Expr): Expr = BVAShiftRight(lhs, amount)
  }

  /** $encodingof `... >>> ...` on `Int`s and `Long`s (logical shift) */
  sealed case class JVMLShiftRight(lhs: Expr, rhs: Expr) extends JVMShift {
    override def bvShift(lhs: Expr, amount: Expr): Expr = BVLShiftRight(lhs, amount)
  }


  /* Array Operations */

  /** $encodingof `Array(elems...)` */
  sealed case class FiniteArray(elems: Seq[Expr], base: Type) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      checkParamTypes(elems.map(_.getType), List.fill(elems.size)(base), unveilUntyped(ArrayType(base)))
    }
  }

  /** $encodingof `Array(elems...)` for huge arrays
    * @param elems   Map from an index to the corresponding element
    * @param default Default value for indexes not in the [[elems]] map
    * @param size    Array length
    */
  sealed case class LargeArray(elems: Map[Int, Expr], default: Expr, size: Expr, base: Type) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      if (s.isSubtypeOf(size.getType, Int32Type())) {
        unveilUntyped(ArrayType(checkParamTypes(
          (default +: elems.values.toSeq).map(_.getType),
          List.fill(elems.size + 1)(base),
          base
        )))
      } else {
        Untyped
      }
    }
  }

  /** $encodingof `array(index)` */
  sealed case class ArraySelect(array: Expr, index: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = getArrayType(array)(stripRefinements) match {
      case ArrayType(base) => checkParamType(index, Int32Type(), base)
      case _ => Untyped
    }
  }

  /** $encodingof `array.updated(index, value)` */
  sealed case class ArrayUpdated(array: Expr, index: Expr, value: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = getArrayType(array)(stripRefinements) match {
      case at @ ArrayType(base) => 
        checkParamTypes(Seq(index, value), Seq(Int32Type(), base), getArrayType(at, ArrayType(s.leastUpperBound(base, value.getTpe(stripRefinements))))(stripRefinements))
      case _ => Untyped
    }
  }

  /** $encodingof `array.length` */
  sealed case class ArrayLength(array: Expr) extends Expr with CachingTyped {
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = getArrayType(array)(stripRefinements) match {
      case ArrayType(_) => Int32Type()
      case _ => Untyped
    }
  }

  /** $encodingof `decreases(measure); body` */
  case class Decreases(measure: Expr, body: Expr) extends Expr with CachingTyped {
    protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = measure.getTpe(stripRefinements) match {
      case Untyped => Untyped
      case _ => body.getTpe(stripRefinements)
    }
  }

  /** $encodingof `max(e1, e2, e3)` */
  case class Max(exprs: Seq[Expr]) extends Expr with CachingTyped {
    require(exprs.nonEmpty)

    protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = {
      checkAllTypes(exprs.map(_.getType), IntegerType(), IntegerType())
    }
  }

  object SplitAnd {
    def apply(lhs: Expr, rhs: Expr): Expr = Annotated(And(lhs, rhs), Seq(SplitVC))

    def many(exprs: Expr*): Expr = {
      val conjuncts = exprs.filter(_ != BooleanLiteral(true))
      if (conjuncts.isEmpty) {
        if (exprs.isEmpty) BooleanLiteral(true) else exprs.head // exprs.head is `true` and might have a position
      }
      else if (conjuncts.size == 1) conjuncts.head
      else conjuncts.tail.foldLeft(conjuncts.head) {
        case (acc, expr) => SplitAnd(acc, expr).setPos(acc)
      }
    }

    def manyJoin(exprs: Seq[Expr]): Expr = many(exprs*)

    def unapply(expr: Expr): Option[Seq[Expr]] = expr match {
      case Annotated(And(exprs), flags) if flags.contains(SplitVC) => Some(exprs.toSeq)
      case _ => None
    }

  }

  /* Recursive Types */

  /** $encodingof of `ADTType(id,tps)<n>` */
  sealed case class RecursiveType(id: Identifier, tps: Seq[Type], index: Expr) extends Type {
    override protected def computeErasedType(using s: Symbols): Type = ADTType(id, tps).getType
  }


  /** $encodingof of `Constructor<size>[tps](args)` */
  sealed case class SizedADT(id: Identifier, tps: Seq[Type], args: Seq[Expr], size: Expr) extends Expr with CachingTyped {
    def getConstructor(using s: Symbols) = s.getConstructor(id, tps)
    override protected def computeTpe(stripRefinements: Boolean)(using s: Symbols): Type = ADT(id, tps, args).getTpe(stripRefinements)
  }

  /* Top type */

  /** $encodingof of Top (with underlying Inox type `tpe`) */
  sealed case class ValueType(tpe: Type) extends Type {
    override protected def computeErasedType(using s: Symbols): Type = tpe.getType
  }

  /* Annotation on types */
  sealed case class AnnotatedType(tpe: Type, flags: Seq[Flag]) extends Type {
    override protected def computeErasedType(using s: Symbols): Type = tpe.getType
  }

}
