/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import inox.collections.*

import smtlib.theories.FloatingPoint.FPLit

/**
 * Transform trees by inserting assertions. Those verify that all array access are valid,
 * casts are legal, no division by zero occur and, when using the [[strictArithmetic]] mode,
 * that the program is exempt of integer overflow and unexpected behaviour.
 */
class AssertionInjector(override val s: ast.Trees, override val t: ast.Trees, val strictArithmetic: Boolean)
                       (using val symbols: s.Symbols)
  extends transformers.ConcreteTreeTransformer(s, t) {

  private var inWrappingMode: Boolean = false
  private def checkOverflow: Boolean = strictArithmetic && !inWrappingMode

  def wrapping[A](enabled: Boolean)(a: => A): A = {
    val old = inWrappingMode
    inWrappingMode = enabled
    val res = a
    inWrappingMode = old
    res
  }

  private def indexUpTo(i: t.Expr, e: t.Expr) = t.And(
    t.GreaterEquals(i, t.Int32Literal(0).copiedFrom(i)).copiedFrom(i),
    t.LessThan(i, e).copiedFrom(e)
  ).copiedFrom(i)

  // small terms that can be duplicated without code or VCs explosion
  private def canDuplicate(e: s.Expr): Boolean = e match {
    case s.Annotated(body, flags) => canDuplicate(body)
    case _: s.BVLiteral => true
    case _: s.IntegerLiteral => true
    case _: s.StringLiteral => true
    case _: s.Variable => true
    case _: s.FPLiteral => true
    case s.Tuple(es) => es.forall(canDuplicate)
    case _ => false
  }

  private def bindIfCannotDuplicate(e: s.Expr, name: String)(f: t.Expr => t.Expr): t.Expr = {
    if (canDuplicate(e)) f(transform(e)).setPos(e)
    else {
      val x = t.ValDef.fresh(name, transform(e.getType)).setPos(e)
      t.Let(x, transform(e), f(x.toVariable)).setPos(e)
    }
  }

  override def transform(e: s.Expr): t.Expr = e match {
    case s.Annotated(body, flags) if flags contains s.Wrapping =>
      t.Annotated(wrapping(true)(transform(body)), flags map transform).copiedFrom(e)

    case s.ArraySelect(a, i) =>
      bindIfCannotDuplicate(a, "a") { ax =>
      bindIfCannotDuplicate(i, "i") { ix =>
        t.Assert(
          indexUpTo(ix, t.ArrayLength(ax).copiedFrom(a)),
          Some("Array index out of range"),
          t.ArraySelect(ax, ix).setPos(e)
        ).copiedFrom(e)
      }}

    case s.ArrayUpdated(a, i, v) =>
      bindIfCannotDuplicate(a, "a") { ax =>
      bindIfCannotDuplicate(i, "i") { ix =>
      bindIfCannotDuplicate(v, "v") { vx =>
        t.Assert(
          indexUpTo(ix, t.ArrayLength(ax).copiedFrom(a)),
          Some("Array index out of range"),
          t.ArrayUpdated(ax, ix, vx).copiedFrom(e)
        ).copiedFrom(e)
      }}}

    case s.LargeArray(elems, default, size, base) =>
      val recElems = elems.view.mapValues(transform).toOrderedMap
      val recDefault = transform(default)
      bindIfCannotDuplicate(size, "sz") { sz =>
        t.Assert(
          t.GreaterEquals(sz, t.Int32Literal(0)),
          Some("Non-negative array size"),
          t.LargeArray(recElems, recDefault, sz, transform(base)).copiedFrom(e)
        ).copiedFrom(e)
      }

    case sel @ s.ADTSelector(recv, selector) =>
      if (sel.constructor.sort.constructors.size == 1)
        t.ADTSelector(transform(recv), selector).copiedFrom(e)
      else
        bindIfCannotDuplicate(recv, "recv") { recvx =>
          t.Assert(
            t.IsConstructor(recvx, sel.constructor.id).copiedFrom(e),
            Some("Cast error"),
            t.ADTSelector(recvx, selector).copiedFrom(e)
          ).copiedFrom(e)
        }

    case BVTyped(true, size, e0 @ s.Plus(lhs0, rhs0)) if checkOverflow =>
      bindIfCannotDuplicate(lhs0, "lhs") { lhsx =>
      bindIfCannotDuplicate(rhs0, "rhs") { rhsx =>
        t.Assert(
          t.Implies(
            t.Equals(signBit(size, lhsx), signBit(size, rhsx)).copiedFrom(e),
            t.Equals(
              signBit(size, lhsx),
              signBit(size, t.Plus(lhsx, rhsx).copiedFrom(e))
            ).copiedFrom(e)
          ).copiedFrom(e),
          Some("Addition overflow"),
          t.Plus(lhsx, rhsx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    // Unsigned addition
    case BVTyped(false, size, e0 @ s.Plus(lhs0, rhs0)) if checkOverflow =>
      bindIfCannotDuplicate(lhs0, "lhs") { lhsx =>
      bindIfCannotDuplicate(rhs0, "rhs") { rhsx =>
        t.Assert(
          // the result must be greater than the lhs
          t.GreaterEquals(
            t.Plus(lhsx, rhsx).copiedFrom(e),
            lhsx
          ).copiedFrom(e),
          Some("Addition overflow"),
          t.Plus(lhsx, rhsx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    case BVTyped(true, size, e0 @ s.Minus(lhs0, rhs0)) if checkOverflow =>
      bindIfCannotDuplicate(lhs0, "lhs") { lhsx =>
      bindIfCannotDuplicate(rhs0, "rhs") { rhsx =>
        t.Assert(
          // If the operands have different sign, then the result must have the same sign as the lhs.
          t.Implies(
            t.Not(t.Equals(
              signBit(size, lhsx),
              signBit(size, rhsx)
            ).copiedFrom(e)).copiedFrom(e),
            t.Equals(
              signBit(size, lhsx),
              signBit(size, t.Minus(lhsx, rhsx).copiedFrom(e))
            ).copiedFrom(e)
          ).copiedFrom(e),
          Some("Subtraction overflow"),
          t.Minus(lhsx, rhsx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    // Unsigned subtraction
    case BVTyped(false, size, e0 @ s.Minus(lhs0, rhs0)) if checkOverflow =>
      bindIfCannotDuplicate(lhs0, "lhs") { lhsx =>
      bindIfCannotDuplicate(rhs0, "rhs") { rhsx =>
        t.Assert(
          // rhs must be smaller than lhs
          t.LessEquals(rhsx, lhsx).copiedFrom(e),
          Some("Subtraction overflow"),
          t.Minus(lhsx, rhsx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    case BVTyped(true, size, e0 @ s.UMinus(n0)) if checkOverflow =>
      bindIfCannotDuplicate(n0, "inner") { innerx =>
        t.Assert(
          // -MinValue overflows
          t.Not(t.Equals(innerx, minValue(size, e.getPos)).copiedFrom(e)).copiedFrom(e),
          Some("Negation overflow"),
          t.UMinus(innerx)
        ).copiedFrom(e)
      }

    case BVTyped(signed, size, e0 @ s.Times(lhs0, rhs0)) if checkOverflow =>
      bindIfCannotDuplicate(lhs0, "lhs") { lhsx =>
      bindIfCannotDuplicate(rhs0, "rhs") { rhsx =>
        // The product of two `size`-bit values fits in `2 * size` bits, so it is computed exactly on that
        // width and compared with the bounds of the `size`-bit type. Checking `rhs == (lhs * rhs) / lhs` in
        // the original width instead needs a bitvector division, which is much harder for the solvers (tens
        // of seconds even for small bounded operands), and it accepts `-1 * MinValue` for signed bitvectors.
        val wide = t.BVType(signed, 2 * size)
        val (lo, hi) =
          if (signed) (-BigInt(2).pow(size - 1), BigInt(2).pow(size - 1) - 1)
          else        (BigInt(0),               BigInt(2).pow(size) - 1)
        val product = t.ValDef.fresh("product", wide).setPos(e)
        val fits = t.And(
          t.GreaterEquals(product.toVariable, t.BVLiteral(signed, lo, 2 * size).copiedFrom(e)).copiedFrom(e),
          t.LessEquals(product.toVariable, t.BVLiteral(signed, hi, 2 * size).copiedFrom(e)).copiedFrom(e)
        ).copiedFrom(e)
        t.Let(
          product,
          t.Times(
            t.BVWideningCast(lhsx, wide).copiedFrom(lhs0),
            t.BVWideningCast(rhsx, wide).copiedFrom(rhs0)
          ).copiedFrom(e),
          t.Assert(fits, Some("Multiplication overflow"), t.Times(lhsx, rhsx).copiedFrom(e)).copiedFrom(e)
        ).copiedFrom(e)
      }}

    case s.Division(n, d) =>
      // Check division by zero, and if requested/meaningful, check for overflow
      bindIfCannotDuplicate(n, "n") { nx =>
      bindIfCannotDuplicate(d, "d") { dx =>

        val rest = e.getType match {
          case s.BVType(true, size) if checkOverflow =>
            // Overflow happens for signed bitvectors with -MinValue / -1
            t.Assert(
              t.Not(t.And(
                t.Equals(nx, minValue(size, n.getPos)).copiedFrom(n),
                t.Equals(dx, t.BVLiteral(true, -1, size).copiedFrom(d))
              ).copiedFrom(e)).copiedFrom(e),
              Some("Division overflow"),
              t.Division(nx, dx).copiedFrom(e)
            ).copiedFrom(e)

          case _ =>
            t.Division(nx, dx).copiedFrom(e)

        }

        d.getType match {
          case s.FPType(_, _) => rest
          case _ =>
            t.Assert(
              t.Not(t.Equals(dx, d.getType match {
                case s.IntegerType() => t.IntegerLiteral(0).copiedFrom(d)
                case s.BVType(signed, i) => t.BVLiteral(signed, 0, i).copiedFrom(d)
                case s.RealType() => t.FractionLiteral(0, 1).copiedFrom(d)
              }).copiedFrom(d)).copiedFrom(d),
              Some("Division by zero"),
              rest
            ).copiedFrom(e)
        }
      }}

    case s.Remainder(n, d) =>
      bindIfCannotDuplicate(n, "n") { nx =>
      bindIfCannotDuplicate(d, "d") { dx =>
        t.Assert(
          t.Not(t.Equals(dx, d.getType match {
            case s.IntegerType() => t.IntegerLiteral(0).copiedFrom(d)
            case s.BVType(signed, i) => t.BVLiteral(signed, 0, i).copiedFrom(d)
          }).copiedFrom(d)).copiedFrom(d),
          Some("Remainder by zero"),
          t.Remainder(nx, dx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    case s.Modulo(n, d) =>
      bindIfCannotDuplicate(n, "n") { nx =>
      bindIfCannotDuplicate(d, "d") { dx =>
        t.Assert(
          t.Not(t.Equals(dx, d.getType match {
            case s.IntegerType() => t.IntegerLiteral(0).copiedFrom(d)
            case s.BVType(signed, i) => t.BVLiteral(signed, 0, i).copiedFrom(d)
          }).copiedFrom(d)).copiedFrom(d),
          Some("Modulo by zero"),
          t.Modulo(nx, dx).copiedFrom(e)
        ).copiedFrom(e)
      }}

    case s.BVUnsignedToSigned(BVTyped(signed, size, bv)) if checkOverflow =>
      assert(!signed)
      bindIfCannotDuplicate(bv, "bv") { x =>
        t.Assert(
          t.LessThan(x, t.BVLiteral(false, BigInt(2) pow (size-1), size).copiedFrom(e)).copiedFrom(e),
          Some("Unsigned to signed overflow"),
          t.BVUnsignedToSigned(x).copiedFrom(e)
        ).copiedFrom(e)
      }

    case s.BVSignedToUnsigned(BVTyped(signed, size, bv)) if checkOverflow =>
      assert(signed)
      bindIfCannotDuplicate(bv, "bv") { x =>
        t.Assert(
          t.GreaterEquals(x, t.BVLiteral(true, 0, size).copiedFrom(e)).copiedFrom(e),
          Some("Signed to unsigned requires >= 0"),
          t.BVSignedToUnsigned(x).copiedFrom(e)
        ).copiedFrom(e)
      }

    case s.BVNarrowingCast(BVTyped(signed1, size1, bv), newType) if checkOverflow =>
      val s.BVType(signed2, size2) = newType
      assert(signed1 == signed2)
      assert(size2 < size1)
      if (!signed1) {
        bindIfCannotDuplicate(bv, "bv") { x =>
          t.Assert(
            t.LessThan(x, t.BVLiteral(false, BigInt(2).pow(size2), size1).copiedFrom(e)).copiedFrom(e),
            Some("Narrowing too large unsigned int"),
            t.BVNarrowingCast(x, t.BVType(signed2, size2).copiedFrom(e)).copiedFrom(e)
          ).copiedFrom(e)
        }
      } else {
        bindIfCannotDuplicate(bv, "bv") { x =>
          t.Assert(
            t.LessThan(x, t.BVLiteral(true, BigInt(2).pow(size2-1), size1).copiedFrom(e)).copiedFrom(e),
            Some("Narrowing too large signed int"),
            t.Assert(
              t.GreaterEquals(x, t.BVLiteral(true, -BigInt(2).pow(size2-1), size1).copiedFrom(e)).copiedFrom(e),
              Some("Narrowing large negative signed int"),
              t.BVNarrowingCast(x, t.BVType(signed2, size2).copiedFrom(e)).copiedFrom(e)
            ).copiedFrom(e)
          ).copiedFrom(e)
        }
      }

    case s.IntToBV(size, signed, value) if checkOverflow =>
      bindIfCannotDuplicate(value, "i") { x =>      // x : IntegerType
        val (lo, hi) =
          if (signed) (-BigInt(2).pow(size - 1), BigInt(2).pow(size - 1) - 1)
          else        (BigInt(0),               BigInt(2).pow(size) - 1)
        t.Assert(
          t.GreaterEquals(x, t.IntegerLiteral(lo).copiedFrom(e)).copiedFrom(e),
          Some("BigInteger to bitvector conversion underflow"),
          t.Assert(
            t.LessEquals(x, t.IntegerLiteral(hi).copiedFrom(e)).copiedFrom(e),
            Some("BigInteger to bitvector conversion overflow"),
            t.IntToBV(size, signed, x).copiedFrom(e)
          ).copiedFrom(e)
        ).copiedFrom(e)
      }


    // Casts from floating point numbers, which have the JVM's semantics in Stainless (see InoxEncoder)
    case s.FPToBV(toSize, true, s.RoundTowardZero, FPTyped(exponent, significand, expr)) if checkOverflow =>
      bindIfCannotDuplicate(expr, "expr") { expr =>
        // a FP -> BV cast of the value `f` is considered safe iff `f` is not NaN and `bvLb < f < bvUb`.
        val bvLb = t.BVLiteral(true, -BigInt(2).pow(toSize-1) - 1, toSize + 1).copiedFrom(e)
        val bvUb = t.BVLiteral(true, BigInt(2).pow(toSize-1), toSize + 1).copiedFrom(e)
        t.Assert(
          t.Not(t.FPIsNaN(expr)).copiedFrom(e),
          Some("Safe floating-point to integer cast non-NaN check"),
          t.Assert( // For this assertion and the next one, we may assume that `expr` is not `NaN`.
            t.FPGreaterEquals(expr, t.FPCast(exponent, significand, t.RoundTowardNegative, bvLb)).copiedFrom(e),
            Some("Safe floating-point to integer cast lower bound"),
            t.Assert(
              t.FPLessEquals(expr, t.FPCast(exponent, significand, t.RoundTowardPositive, bvUb)).copiedFrom(e),
              Some("Safe floating-point to integer cast upper bound"),
              t.FPToBV(toSize, true, t.RoundTowardZero, expr).copiedFrom(e)
            ).copiedFrom(e)
          ).copiedFrom(e)
        ).copiedFrom(e)
      }

    case BVTyped(signed, size, Shift(jvm, rhs, recons)) if strictArithmetic =>
      bindIfCannotDuplicate(rhs, "rhs") { rhsx =>
        // the amount must be less than the width: on the JVM, `1 << 32 == 1`, but SMT-LIB `bvshl` gives 0
        val leq = t.LessEquals(rhsx, t.BVLiteral(signed, size - 1, size).copiedFrom(rhs)).copiedFrom(rhs)
        // positivity check is only relevant for signed bitvectors
        val pos = t.GreaterEquals(rhsx, zero(true, size, rhs.getPos)).copiedFrom(rhs)
        // TODO: explain why `checkOverflow` here and `strictArithmetic` in the guard?
        val range = if (signed && checkOverflow) t.And(pos, leq).copiedFrom(rhs) else leq
        // Ensure the operation doesn't shift more bits than there are.
        t.Assert(range, Some("Shift semantics"), recons(shiftAmount(jvm, size, rhsx))).copiedFrom(e)
      }

    case BVTyped(_, size, Shift(true, rhs, recons)) =>
      recons(shiftAmount(true, size, transform(rhs)))

    case s.FPGreaterEquals(e1, e2) if checkOverflow => checkNaNBinop(e)(t.FPGreaterEquals.apply, e1, e2)
    case s.FPLessEquals(e1, e2) if checkOverflow => checkNaNBinop(e)(t.FPLessEquals.apply, e1, e2)
    case s.FPGreaterThan(e1, e2) if checkOverflow => checkNaNBinop(e)(t.FPGreaterThan.apply, e1, e2)
    case s.FPLessThan(e1, e2) if checkOverflow => checkNaNBinop(e)(t.FPLessThan.apply, e1, e2)
    case s.FPEquals(e1, e2) if checkOverflow => checkNaNBinop(e)(t.FPEquals.apply, e1, e2)

    case _ => super.transform(e)
  }

  private object BVTyped {
    def unapply(e: s.Expr): Option[(Boolean, Int, s.Expr)] = e.getType match {
      case s.BVType(signed, size) => Some((signed, size, e))
      case _ => None
    }
  }

  private object FPTyped {
    def unapply(e: s.Expr): Option[(Int, Int, s.Expr)] = e.getType match {
      case s.FPType(exponent, significand) => Some((exponent, significand, e))
      case _ => None
    }
  }

  private object Shift {
    /** Extracts whether a shift has the JVM semantics (see [[ast.Expressions.JVMShift]]), its amount, and
      * a function building the bit-vector shift of its transformed left-hand side by a given amount. */
    def unapply(e: s.Expr): Option[(Boolean, s.Expr, t.Expr => t.Expr)] = e match {
      case s.BVShiftLeft(lhs, rhs) => Some((false, rhs, (r: t.Expr) => t.BVShiftLeft(transform(lhs), r).copiedFrom(e)))
      case s.BVAShiftRight(lhs, rhs) => Some((false, rhs, (r: t.Expr) => t.BVAShiftRight(transform(lhs), r).copiedFrom(e)))
      case s.BVLShiftRight(lhs, rhs) => Some((false, rhs, (r: t.Expr) => t.BVLShiftRight(transform(lhs), r).copiedFrom(e)))
      case s.JVMShiftLeft(lhs, rhs) => Some((true, rhs, (r: t.Expr) => t.BVShiftLeft(transform(lhs), r).copiedFrom(e)))
      case s.JVMAShiftRight(lhs, rhs) => Some((true, rhs, (r: t.Expr) => t.BVAShiftRight(transform(lhs), r).copiedFrom(e)))
      case s.JVMLShiftRight(lhs, rhs) => Some((true, rhs, (r: t.Expr) => t.BVLShiftRight(transform(lhs), r).copiedFrom(e)))
      case _ => None
    }
  }

  /** The `amount` of the bit-vector shift a shift of `size` bits is lowered to.
    *
    * On the JVM, the amount of `Int` and `Long` shifts is taken modulo the width (`1 << 33 == 2`), whereas
    * SMT-LIB shifts give 0 (or -1) for amounts at least the width. The amount of a shift with the JVM
    * semantics (`jvm`) is masked accordingly, unless [[checkOverflow]] ensures it is between 0 and
    * `size - 1`. The other shifts are those of `stainless.math.Unsigned`, which give 0 for such amounts. */
  private def shiftAmount(jvm: Boolean, size: Int, amount: t.Expr): t.Expr =
    if (jvm && !checkOverflow)
      t.BVAnd(amount, t.BVLiteral(true, size - 1, size).copiedFrom(amount)).copiedFrom(amount)
    else amount

  private def checkNaNBinop(e: s.Expr)(binop: (t.Expr, t.Expr) => t.Expr, e1: s.Expr, e2: s.Expr): t.Expr = {
    bindIfCannotDuplicate(e1, "e1") { e1x =>
      bindIfCannotDuplicate(e2, "e2") { e2x =>
        t.Assert(
          t.And(
            t.Not(t.FPIsNaN(e1x).copiedFrom(e)).copiedFrom(e),
            t.Not(t.FPIsNaN(e2x).copiedFrom(e)).copiedFrom(e)
          ).copiedFrom(e),
          Some("Comparison with NaN"),
          binop(e1x, e2x).copiedFrom(e)
        ).copiedFrom(e)
      }
    }
  }

  private def signBit(size: Int, e: t.Expr): t.Expr = {
    val mask = t.BVLiteral(true, BigInt(1) << (size - 1), size).copiedFrom(e)
    val sign = t.BVAnd(e, mask).copiedFrom(e)
    sign
  }

  private def minValue(size: Int, pos: inox.utils.Position) =
    t.BVLiteral(true, -BigInt(2).pow(size - 1), size).setPos(pos)

  private def zero(signed: Boolean, size: Int, pos: inox.utils.Position) =
    t.BVLiteral(signed, 0, size).setPos(pos)
}

object AssertionInjector {
  def apply(p: Program, ctx: inox.Context): inox.transformers.SymbolTransformer {
    val s: p.trees.type
    val t: p.trees.type
  } = {
    class InjectorImpl(override val s: p.trees.type,
                       override val t: p.trees.type)
                      (using override val symbols: p.symbols.type)
      extends AssertionInjector(s, t, ctx.options.findOptionOrDefault(optStrictArithmetic))
    val injector = new InjectorImpl(p.trees, p.trees)(using p.symbols)

    class TransformerImpl(override val s: p.trees.type, override val t: p.trees.type)
      extends inox.transformers.SymbolTransformer {
      import s._

      def transform(syms: Symbols): Symbols = {
        NoSymbols
          .withFunctions(syms.functions.values.toSeq.map { fd =>
            injector.wrapping(fd.flags.contains(s.Wrapping)) {
              new FunDef(
                fd.id,
                fd.tparams map injector.transform,
                fd.params map injector.transform,
                injector.transform(fd.returnType),
                injector.transform(fd.fullBody),
                fd.flags map injector.transform
              ).copiedFrom(fd)
            }
          })
          .withSorts(syms.sorts.values.toSeq.map(injector.transform))
      }
    }

    new TransformerImpl(p.trees, p.trees)
  }
}
