/* Copyright 2009-2026 EPFL, Lausanne */

// Generated from semantics.md by inox.semantics.Codegen. Do not edit: change semantics.md
// and regenerate (see proofs/README.md).

package stainless.semantics.generated

import scala.language.unsafeNulls

object Semantics {
  type Id = inox.Identifier

  /** The euclidean quotient and remainder, as `div` and `mod` in the semantics; 0 and `a` for a
    * zero `b`, where the semantics leaves them unused. */
  def ediv(a: BigInt, b: BigInt): BigInt = if (b == 0) BigInt(0) else (a - emod(a, b)) / b
  def emod(a: BigInt, b: BigInt): BigInt = if (b == 0) a else a.mod(b.abs)

  sealed abstract class List[+T]
  final case class Nil() extends List[Nothing]
  final case class Cons[+T](head: T, tail: List[T]) extends List[T]

  sealed abstract class Option[+T]
  final case class None() extends Option[Nothing]
  final case class Some[+T](value: T) extends Option[T]

  sealed abstract class Result[+T]
  final case class Ok[+T](value: T) extends Result[T]
  final case class Stuck() extends Result[Nothing]
  final case class OutOfFuel() extends Result[Nothing]

  sealed abstract class Value
  final case class IntV(value: BigInt) extends Value
  final case class BoolV(value: Boolean) extends Value
  final case class UnitV() extends Value
  final case class CharV(code: BigInt) extends Value
  final case class RealV(num: BigInt, den: BigInt) extends Value
  final case class StringV(chars: List[BigInt]) extends Value
  final case class BVV(signed: Boolean, width: BigInt, bits: BigInt) extends Value
  final case class FPV(exponent: BigInt, significand: BigInt, bits: BigInt) extends Value
  final case class RoundingModeV(mode: RoundingMode) extends Value
  final case class TupleV(elems: List[Value]) extends Value
  final case class ClosureV(params: List[Param], body: Expr, env: Env) extends Value
  final case class SetV(base: Type, elems: List[Value]) extends Value
  final case class BagV(base: Type, entries: List[BagEntry]) extends Value
  final case class MapV(keys: Type, values: Type, entries: List[MapEntry], default: Value) extends Value
  final case class ADTV(ctor: Id, tps: List[Type], args: List[Value]) extends Value
  final case class PropV(term: Expr, env: Env) extends Value
  final case class ArrayV(elems: List[Value]) extends Value

  final case class BagEntry(elem: Value, count: BigInt)

  final case class MapEntry(key: Value, value: Value)

  sealed abstract class Type
  final case class IntegerType() extends Type
  final case class BooleanType() extends Type
  final case class UnitType() extends Type
  final case class CharType() extends Type
  final case class RealType() extends Type
  final case class StringType() extends Type
  final case class BVType(signed: Boolean, width: BigInt) extends Type
  final case class FPType(exponent: BigInt, significand: BigInt) extends Type
  final case class RoundingModeType() extends Type
  final case class TypeParameter(id: Id) extends Type
  final case class TupleType(elems: List[Type]) extends Type
  final case class SetType(elem: Type) extends Type
  final case class BagType(elem: Type) extends Type
  final case class MapType(from: Type, to: Type) extends Type
  final case class FunctionType(from: List[Type], to: Type) extends Type
  final case class ADTType(sort: Id, args: List[Type]) extends Type
  final case class RefinementType(id: Id, base: Type, prop: Expr) extends Type
  final case class PropType() extends Type
  final case class PiType(params: List[Param], to: Type) extends Type
  final case class SigmaType(params: List[Param], to: Type) extends Type
  final case class ArrayType(base: Type) extends Type

  final case class Param(id: Id, tpe: Type)

  sealed abstract class Expr
  final case class Assume(pred: Expr, body: Expr) extends Expr
  final case class Variable(id: Id) extends Expr
  final case class Let(id: Id, value: Expr, body: Expr) extends Expr
  final case class Application(callee: Expr, args: List[Expr]) extends Expr
  final case class Lambda(params: List[Param], body: Expr) extends Expr
  final case class Forall(params: List[Param], body: Expr) extends Expr
  final case class UninterpretedCall(id: Id, tps: List[Type], args: List[Expr]) extends Expr
  final case class Error() extends Expr
  final case class FunctionInvocation(id: Id, tps: List[Type], args: List[Expr]) extends Expr
  final case class IfExpr(cond: Expr, thenn: Expr, elze: Expr) extends Expr
  final case class CharLiteral(code: BigInt) extends Expr
  final case class BVLiteral(signed: Boolean, width: BigInt, bits: BigInt) extends Expr
  final case class IntegerLiteral(value: BigInt) extends Expr
  final case class FractionLiteral(num: BigInt, den: BigInt) extends Expr
  final case class FPLiteral(exponent: BigInt, significand: BigInt, bits: BigInt) extends Expr
  final case class BooleanLiteral(value: Boolean) extends Expr
  final case class StringLiteral(chars: List[BigInt]) extends Expr
  final case class UnitLiteral() extends Expr
  final case class RoundNearestTiesToEven() extends Expr
  final case class RoundNearestTiesToAway() extends Expr
  final case class RoundTowardPositive() extends Expr
  final case class RoundTowardNegative() extends Expr
  final case class RoundTowardZero() extends Expr
  final case class ADT(id: Id, tps: List[Type], args: List[Expr]) extends Expr
  final case class IsConstructor(expr: Expr, id: Id) extends Expr
  final case class ADTSelector(adt: Expr, selector: Id) extends Expr
  final case class Equals(lhs: Expr, rhs: Expr) extends Expr
  final case class And(exprs: List[Expr]) extends Expr
  final case class Or(exprs: List[Expr]) extends Expr
  final case class Implies(lhs: Expr, rhs: Expr) extends Expr
  final case class Not(expr: Expr) extends Expr
  final case class StringConcat(lhs: Expr, rhs: Expr) extends Expr
  final case class SubString(expr: Expr, start: Expr, end: Expr) extends Expr
  final case class StringLength(expr: Expr) extends Expr
  final case class Plus(lhs: Expr, rhs: Expr) extends Expr
  final case class Minus(lhs: Expr, rhs: Expr) extends Expr
  final case class UMinus(expr: Expr) extends Expr
  final case class Times(lhs: Expr, rhs: Expr) extends Expr
  final case class Division(lhs: Expr, rhs: Expr) extends Expr
  final case class Remainder(lhs: Expr, rhs: Expr) extends Expr
  final case class Modulo(lhs: Expr, rhs: Expr) extends Expr
  final case class LessThan(lhs: Expr, rhs: Expr) extends Expr
  final case class GreaterThan(lhs: Expr, rhs: Expr) extends Expr
  final case class LessEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class GreaterEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class BVNot(expr: Expr) extends Expr
  final case class BVAnd(lhs: Expr, rhs: Expr) extends Expr
  final case class BVOr(lhs: Expr, rhs: Expr) extends Expr
  final case class BVXor(lhs: Expr, rhs: Expr) extends Expr
  final case class BVShiftLeft(lhs: Expr, rhs: Expr) extends Expr
  final case class BVAShiftRight(lhs: Expr, rhs: Expr) extends Expr
  final case class BVLShiftRight(lhs: Expr, rhs: Expr) extends Expr
  final case class BVNarrowingCast(expr: Expr, width: BigInt) extends Expr
  final case class BVWideningCast(expr: Expr, width: BigInt) extends Expr
  final case class BVUnsignedToSigned(expr: Expr) extends Expr
  final case class BVSignedToUnsigned(expr: Expr) extends Expr
  final case class BVToInt(expr: Expr) extends Expr
  final case class IntToBV(width: BigInt, signed: Boolean, expr: Expr) extends Expr
  final case class FPEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class FPAdd(rm: Expr, lhs: Expr, rhs: Expr) extends Expr
  final case class FPSub(rm: Expr, lhs: Expr, rhs: Expr) extends Expr
  final case class FPUMinus(expr: Expr) extends Expr
  final case class FPFMA(rm: Expr, e1: Expr, e2: Expr, e3: Expr) extends Expr
  final case class FPMul(rm: Expr, lhs: Expr, rhs: Expr) extends Expr
  final case class FPDiv(rm: Expr, lhs: Expr, rhs: Expr) extends Expr
  final case class FPAbs(expr: Expr) extends Expr
  final case class FPMax(lhs: Expr, rhs: Expr) extends Expr
  final case class FPMin(lhs: Expr, rhs: Expr) extends Expr
  final case class FPRound(rm: Expr, expr: Expr) extends Expr
  final case class Sqrt(rm: Expr, expr: Expr) extends Expr
  final case class FPCast(exponent: BigInt, significand: BigInt, rm: Expr, expr: Expr) extends Expr
  final case class FPFromBinary(exponent: BigInt, significand: BigInt, expr: Expr) extends Expr
  final case class FPToBV(width: BigInt, signed: Boolean, rm: Expr, expr: Expr) extends Expr
  final case class FPToReal(expr: Expr) extends Expr
  final case class FPLessThan(lhs: Expr, rhs: Expr) extends Expr
  final case class FPGreaterThan(lhs: Expr, rhs: Expr) extends Expr
  final case class FPLessEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class FPGreaterEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class FPIsZero(expr: Expr) extends Expr
  final case class FPIsInfinite(expr: Expr) extends Expr
  final case class FPIsNaN(expr: Expr) extends Expr
  final case class FPIsNegative(expr: Expr) extends Expr
  final case class FPIsPositive(expr: Expr) extends Expr
  final case class FPIsNormal(expr: Expr) extends Expr
  final case class FPIsSubnormal(expr: Expr) extends Expr
  final case class Tuple(exprs: List[Expr]) extends Expr
  final case class TupleSelect(tuple: Expr, index: BigInt) extends Expr
  final case class FiniteSet(elems: List[Expr], base: Type) extends Expr
  final case class SetAdd(set: Expr, elem: Expr) extends Expr
  final case class ElementOfSet(elem: Expr, set: Expr) extends Expr
  final case class SubsetOf(lhs: Expr, rhs: Expr) extends Expr
  final case class SetIntersection(lhs: Expr, rhs: Expr) extends Expr
  final case class SetUnion(lhs: Expr, rhs: Expr) extends Expr
  final case class SetDifference(lhs: Expr, rhs: Expr) extends Expr
  final case class FiniteBag(elems: List[ExprPair], base: Type) extends Expr
  final case class BagAdd(bag: Expr, elem: Expr) extends Expr
  final case class MultiplicityInBag(elem: Expr, bag: Expr) extends Expr
  final case class BagIntersection(lhs: Expr, rhs: Expr) extends Expr
  final case class BagUnion(lhs: Expr, rhs: Expr) extends Expr
  final case class BagDifference(lhs: Expr, rhs: Expr) extends Expr
  final case class FiniteMap(pairs: List[ExprPair], default: Expr, keys: Type, values: Type) extends Expr
  final case class MapApply(map: Expr, key: Expr) extends Expr
  final case class MapUpdated(map: Expr, key: Expr, value: Expr) extends Expr
  final case class MapMerge(mask: Expr, map1: Expr, map2: Expr) extends Expr
  final case class PropAnd(exprs: List[Expr]) extends Expr
  final case class PropOr(exprs: List[Expr]) extends Expr
  final case class PropImplies(lhs: Expr, rhs: Expr) extends Expr
  final case class PropNot(expr: Expr) extends Expr
  final case class PropEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class PropIf(cond: Expr, thenn: Expr, elze: Expr) extends Expr
  final case class PropAssume(pred: Expr, body: Expr) extends Expr
  final case class ExtEquals(lhs: Expr, rhs: Expr) extends Expr
  final case class ExtElementOfSet(elem: Expr, set: Expr) extends Expr
  final case class ExtSubsetOf(lhs: Expr, rhs: Expr) extends Expr
  final case class NoTree() extends Expr
  final case class Choose(res: Id, tps: List[Type], args: List[Expr], tpe: Type, pred: Expr) extends Expr
  final case class Require(pred: Expr, body: Expr) extends Expr
  final case class Annotated(body: Expr) extends Expr
  final case class Ensuring(body: Expr, res: Id, post: Expr) extends Expr
  final case class Assert(pred: Expr, body: Expr) extends Expr
  final case class MatchExpr(scrutinee: Expr, cases: List[MatchCase]) extends Expr
  final case class Passes(in: Expr, out: Expr, cases: List[MatchCase]) extends Expr
  final case class JVMDivision(lhs: Expr, rhs: Expr) extends Expr
  final case class JVMRemainder(lhs: Expr, rhs: Expr) extends Expr
  final case class JVMShiftLeft(lhs: Expr, rhs: Expr) extends Expr
  final case class JVMAShiftRight(lhs: Expr, rhs: Expr) extends Expr
  final case class JVMLShiftRight(lhs: Expr, rhs: Expr) extends Expr
  final case class FiniteArray(elems: List[Expr]) extends Expr
  final case class LargeArray(elems: List[ArrayEntry], default: Expr, size: Expr) extends Expr
  final case class ArraySelect(array: Expr, index: Expr) extends Expr
  final case class ArrayUpdated(array: Expr, index: Expr, value: Expr) extends Expr
  final case class ArrayLength(array: Expr) extends Expr
  final case class Decreases(body: Expr) extends Expr
  final case class Max(exprs: List[Expr]) extends Expr
  final case class SizedADT(id: Id, tps: List[Type], args: List[Expr], size: Expr) extends Expr

  final case class ExprPair(fst: Expr, snd: Expr)

  final case class FunDef(id: Id, tparams: List[Id], params: List[Id], ptypes: List[Type], result: Type, body: Expr)

  final case class Constructor(id: Id, sort: Id, fields: List[Param])

  final case class Sort(id: Id, tparams: List[Id], invariant: Option[Id], equality: Option[Id])

  final case class Interpretation(id: Id, tps: List[Type], params: List[Id], body: Expr)

  sealed abstract class FunctionEquality
  final case class NoFunctionEquality() extends FunctionEquality
  final case class ExtensionalEquality() extends FunctionEquality

  sealed abstract class FunctionTypes
  final case class PartialFunctions() extends FunctionTypes
  final case class TotalFunctions() extends FunctionTypes

  final case class Program(functions: List[FunDef], constructors: List[Constructor], sorts: List[Sort], interpretations: List[Interpretation], equality: FunctionEquality, function_types: FunctionTypes)

  final case class Binding(id: Id, value: Value)

  final case class TypeBinding(id: Id, tpe: Type, env: List[TypeBinding])

  final case class Env(types: List[TypeBinding], vars: List[Binding])

  sealed abstract class BitOp
  final case class AndOp() extends BitOp
  final case class OrOp() extends BitOp
  final case class XorOp() extends BitOp
  final case class ShiftLeftOp() extends BitOp
  final case class AShiftRightOp() extends BitOp
  final case class LShiftRightOp() extends BitOp

  sealed abstract class RoundingMode
  final case class RNE() extends RoundingMode
  final case class RNA() extends RoundingMode
  final case class RTP() extends RoundingMode
  final case class RTN() extends RoundingMode
  final case class RTZ() extends RoundingMode

  final case class Rat(num: BigInt, den: BigInt)

  sealed abstract class FPOp
  final case class FPAddOp() extends FPOp
  final case class FPSubOp() extends FPOp
  final case class FPMulOp() extends FPOp
  final case class FPDivOp() extends FPOp
  final case class FPMinOp() extends FPOp
  final case class FPMaxOp() extends FPOp

  sealed abstract class FPRel
  final case class FPEqRel() extends FPRel
  final case class FPLtRel() extends FPRel
  final case class FPLeRel() extends FPRel

  sealed abstract class FPClass
  final case class ZeroClass() extends FPClass
  final case class InfiniteClass() extends FPClass
  final case class NaNClass() extends FPClass
  final case class NegativeClass() extends FPClass
  final case class PositiveClass() extends FPClass
  final case class NormalClass() extends FPClass
  final case class SubnormalClass() extends FPClass

  sealed abstract class BagOp
  final case class IntersectionOp() extends BagOp
  final case class UnionOp() extends BagOp
  final case class DifferenceOp() extends BagOp

  final case class Instance(id: Id, tps: List[Type], params: List[Type], result: Type)

  final case class IdPair(fst: Id, snd: Id)

  final case class ArrayEntry(index: BigInt, value: Expr)

  final case class MatchCase(pattern: Pattern, guard: Option[Expr], rhs: Expr)

  sealed abstract class Pattern
  final case class WildcardPattern(binder: Option[Id]) extends Pattern
  final case class ADTPattern(binder: Option[Id], id: Id, subs: List[Pattern]) extends Pattern
  final case class TuplePattern(binder: Option[Id], subs: List[Pattern]) extends Pattern
  final case class LiteralPattern(binder: Option[Id], lit: Expr) extends Pattern
  final case class AlternativePattern(binder: Option[Id], subs: List[Pattern]) extends Pattern
  final case class RefinementPattern(underlying: Pattern, param: Id, pred: Expr) extends Pattern
  final case class UnapplyPattern(binder: Option[Id], recs: List[Expr], id: Id, tps: List[Type], is_empty: Id, is_empty_tps: List[Type], get: Id, get_tps: List[Type], subs: List[Pattern]) extends Pattern

  final case class ArrayEntryValue(index: BigInt, value: Value)

  /** The functions of the semantics. Those that quantify over values are abstract, and a
    * subclass gives them. */
  abstract class Evaluator {
    def lookup_var(vars: List[Binding], x: Id): Result[Value] =
      ((vars) match {
        case Nil() => Stuck()
        case Cons(Binding(y, v), rest) => (if ((x == y)) {
            Ok(v)
          } else {
            lookup_var(rest, x)
          })
      })

    def lookup_type(types: List[TypeBinding], x: Id): Option[TypeBinding] =
      ((types) match {
        case Nil() => None()
        case Cons(b, rest) => ((b) match {
            case TypeBinding(y, _, _) => (if ((x == y)) {
                Some(b)
              } else {
                lookup_type(rest, x)
              })
          })
      })

    def bind_types(ids: List[Id], tps: List[Type], env: List[TypeBinding]): List[TypeBinding] =
      ((ids) match {
        case Nil() => Nil()
        case Cons(x, xs) => ((tps) match {
            case Nil() => Nil()
            case Cons(t, ts) => Cons(TypeBinding(x, t, env), bind_types(xs, ts, env))
          })
      })

    def env_types(env: Env): List[TypeBinding] =
      ((env) match {
        case Env(tys, _) => tys
      })

    def env_vars(env: Env): List[Binding] =
      ((env) match {
        case Env(_, vars) => vars
      })

    def env_bind(env: Env, x: Id, v: Value): Env =
      ((env) match {
        case Env(tys, vars) => Env(tys, Cons(Binding(x, v), vars))
      })

    def param_ids(ps: List[Param]): List[Id] =
      ((ps) match {
        case Nil() => Nil()
        case Cons(Param(x, _), rest) => Cons(x, param_ids(rest))
      })

    def bind_all(ids: List[Id], vs: List[Value]): Result[List[Binding]] =
      ((ids) match {
        case Nil() => ((vs) match {
            case Nil() => Ok(Nil())
            case _ => Stuck()
          })
        case Cons(x, xs) => ((vs) match {
            case Nil() => Stuck()
            case Cons(v, rest) => bind_all(xs, rest) match {
                case Ok(bs) => Ok(Cons(Binding(x, v), bs))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
          })
      })

    def lookup_fun(fs: List[FunDef], f: Id): Result[FunDef] =
      ((fs) match {
        case Nil() => Stuck()
        case Cons(fd, rest) => ((fd) match {
            case FunDef(g, _, _, _, _, _) => (if ((f == g)) {
                Ok(fd)
              } else {
                lookup_fun(rest, f)
              })
          })
      })

    def lookup_ctor(cs: List[Constructor], c: Id): Result[Constructor] =
      ((cs) match {
        case Nil() => Stuck()
        case Cons(k, rest) => ((k) match {
            case Constructor(d, _, _) => (if ((c == d)) {
                Ok(k)
              } else {
                lookup_ctor(rest, c)
              })
          })
      })

    def lookup_sort(ss: List[Sort], s: Id): Result[Sort] =
      ((ss) match {
        case Nil() => Stuck()
        case Cons(srt, rest) => ((srt) match {
            case Sort(t, _, _, _) => (if ((s == t)) {
                Ok(srt)
              } else {
                lookup_sort(rest, s)
              })
          })
      })

    def select_field(fields: List[Param], args: List[Value], sel: Id): Result[Value] =
      ((fields) match {
        case Nil() => Stuck()
        case Cons(Param(f, _), fs) => ((args) match {
            case Nil() => Stuck()
            case Cons(v, vs) => (if ((f == sel)) {
                Ok(v)
              } else {
                select_field(fs, vs, sel)
              })
          })
      })

    def call(v_P: Program, guarded: Boolean, fuel: BigInt, f: Id, tps: List[Type], tenv: List[TypeBinding], vs: List[Value]): Result[Value] =
      (if ((fuel <= BigInt(0))) {
        OutOfFuel()
      } else {
        ((v_P) match {
          case Program(fs, _, _, _, _, _) => lookup_fun(fs, f) match {
              case Ok(fd) => ((fd) match {
                case FunDef(_, tparams, params, _, _, body) => bind_all(params, vs) match {
                    case Ok(bs) => eval(v_P, guarded, (fuel - BigInt(1)), Env(bind_types(tparams, tps, tenv), bs), body)
                    case Stuck() => Stuck()
                    case OutOfFuel() => OutOfFuel()
                  }
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
        })
      })

    def eval(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[Value] = e match {
      case Assume(pred, body) =>
        eval_bool(v_P, guarded, fuel, env, pred) match {
          case Ok(b) => (if (b) {
            eval(v_P, guarded, fuel, env, body)
          } else {
            Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Variable(x) =>
        lookup_var(env_vars(env), x)
      case Let(x, value, body) =>
        eval(v_P, guarded, fuel, env, value) match {
          case Ok(v) => eval(v_P, guarded, fuel, env_bind(env, x, v), body)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Application(callee, args) =>
        eval(v_P, guarded, fuel, env, callee) match {
          case Ok(f) => eval_list(v_P, guarded, fuel, env, args) match {
            case Ok(vs) => apply(v_P, guarded, fuel, f, vs)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Lambda(params, body) =>
        Ok(ClosureV(params, body, capture(env, e)))
      case Forall(params, body) =>
        Ok(PropV(e, capture(env, e)))
      case UninterpretedCall(f, tps, args) =>
        eval_list(v_P, guarded, fuel, env, args) match {
          case Ok(vs) => (if ((fuel <= BigInt(0))) {
            OutOfFuel()
          } else {
            ((v_P) match {
              case Program(_, _, _, is, _, _) => lookup_interpretation(is, f, erase_all(resolve_all(env_types(env), tps))) match {
                  case Ok(i) => ((i) match {
                    case Interpretation(_, _, params, body) => bind_all(params, vs) match {
                        case Ok(bs) => eval(v_P, guarded, (fuel - BigInt(1)), Env(Nil(), bs), body)
                        case Stuck() => Stuck()
                        case OutOfFuel() => OutOfFuel()
                      }
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
            })
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Error() =>
        Stuck()
      case FunctionInvocation(f, tps, args) =>
        eval_list(v_P, guarded, fuel, env, args) match {
          case Ok(vs) => call(v_P, guarded, fuel, f, tps, env_types(env), vs)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case IfExpr(cond, thenn, elze) =>
        eval_bool(v_P, guarded, fuel, env, cond) match {
          case Ok(b) => (if (b) {
            eval(v_P, guarded, fuel, env, thenn)
          } else {
            eval(v_P, guarded, fuel, env, elze)
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case CharLiteral(c) =>
        Ok(CharV(c))
      case BVLiteral(s, w, x) =>
        Ok(BVV(s, w, x))
      case IntegerLiteral(i) =>
        Ok(IntV(i))
      case FractionLiteral(n, d) =>
        real(n, d)
      case FPLiteral(e, s, x) =>
        Ok(FPV(e, s, fp_canonical(e, s, x)))
      case BooleanLiteral(b) =>
        Ok(BoolV(b))
      case StringLiteral(cs) =>
        Ok(StringV(cs))
      case UnitLiteral() =>
        Ok(UnitV())
      case RoundNearestTiesToEven() =>
        Ok(RoundingModeV(RNE()))
      case RoundNearestTiesToAway() =>
        Ok(RoundingModeV(RNA()))
      case RoundTowardPositive() =>
        Ok(RoundingModeV(RTP()))
      case RoundTowardNegative() =>
        Ok(RoundingModeV(RTN()))
      case RoundTowardZero() =>
        Ok(RoundingModeV(RTZ()))
      case ADT(c, tps, args) =>
        eval_list(v_P, guarded, fuel, env, args) match {
          case Ok(vs) => construct(v_P, guarded, fuel, env, c, tps, vs)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case IsConstructor(adt, c) =>
        eval(v_P, guarded, fuel, env, adt) match {
          case Ok(v) => ((v) match {
            case ADTV(d, _, _) => Ok(BoolV((c == d)))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case ADTSelector(adt, sel) =>
        eval(v_P, guarded, fuel, env, adt) match {
          case Ok(v) => ((v) match {
            case ADTV(c, _, vs) => ((v_P) match {
                case Program(_, cs, _, _, _, _) => lookup_ctor(cs, c) match {
                    case Ok(k) => ((k) match {
                      case Constructor(_, _, fields) => select_field(fields, vs, sel)
                    })
                    case Stuck() => Stuck()
                    case OutOfFuel() => OutOfFuel()
                  }
              })
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Equals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => value_eq(v_P, fuel, a, b) match {
              case Ok(same) => Ok(BoolV(same))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case And(es) =>
        eval_and(v_P, guarded, fuel, env, es)
      case Or(es) =>
        eval_or(v_P, guarded, fuel, env, es)
      case Implies(lhs, rhs) =>
        eval_bool(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => (if (a) {
            eval_bool(v_P, guarded, fuel, env, rhs) match {
              case Ok(b) => Ok(BoolV(b))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          } else {
            Ok(BoolV(true))
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Not(expr) =>
        eval_bool(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => Ok(BoolV(!(a)))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case StringConcat(lhs, rhs) =>
        eval_string(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval_string(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => Ok(StringV(append_chars(a, b)))
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SubString(expr, start, end) =>
        eval_string(v_P, guarded, fuel, env, expr) match {
          case Ok(cs) => eval_int(v_P, guarded, fuel, env, start) match {
            case Ok(b) => eval_int(v_P, guarded, fuel, env, end) match {
              case Ok(c) => (if (((b < BigInt(0)) || (c <= b))) {
                Ok(StringV(Nil()))
              } else {
                Ok(StringV(take((c - b), drop(b, cs))))
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case StringLength(expr) =>
        eval_string(v_P, guarded, fuel, env, expr) match {
          case Ok(cs) => Ok(IntV(length(cs)))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Plus(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_plus(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Minus(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_minus(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case UMinus(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => arith_neg(a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Times(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_times(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Division(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_div(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Remainder(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_rem(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Modulo(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_mod(a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case LessThan(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_lt(a, b) match {
              case Ok(r) => Ok(BoolV(r))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case GreaterThan(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_lt(b, a) match {
              case Ok(r) => Ok(BoolV(r))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case LessEquals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_le(a, b) match {
              case Ok(r) => Ok(BoolV(r))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case GreaterEquals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => arith_le(b, a) match {
              case Ok(r) => Ok(BoolV(r))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVNot(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case BVV(s, w, x) => Ok(BVV(s, w, ((pow2(w) - BigInt(1)) - x)))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVAnd(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(AndOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVOr(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(OrOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVXor(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(XorOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVShiftLeft(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(ShiftLeftOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVAShiftRight(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(AShiftRightOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVLShiftRight(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => bv_binary(LShiftRightOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVNarrowingCast(expr, w) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => bv_cast(a, w)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVWideningCast(expr, w) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => bv_cast(a, w)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVUnsignedToSigned(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case BVV(false, w, x) => Ok(BVV(true, w, x))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVSignedToUnsigned(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case BVV(true, w, x) => Ok(BVV(false, w, x))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BVToInt(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case BVV(s, w, x) => Ok(IntV(bv_int(s, w, x)))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case IntToBV(w, s, expr) =>
        eval_int(v_P, guarded, fuel, env, expr) match {
          case Ok(i) => Ok(bv(s, w, i))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPEquals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_rel(FPEqRel(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPAdd(rm, lhs, rhs) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, lhs) match {
            case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
              case Ok(b) => fp_binary(FPAddOp(), m, a, b)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPSub(rm, lhs, rhs) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, lhs) match {
            case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
              case Ok(b) => fp_binary(FPSubOp(), m, a, b)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPUMinus(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case FPV(e, s, x) => Ok(FPV(e, s, fp_neg(e, s, x)))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPFMA(rm, e1, e2, e3) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, e1) match {
            case Ok(a) => eval(v_P, guarded, fuel, env, e2) match {
              case Ok(b) => eval(v_P, guarded, fuel, env, e3) match {
                case Ok(c) => ((a) match {
                  case FPV(e, s, x) => ((b) match {
                      case FPV(e2, s2, y) => ((c) match {
                          case FPV(e3, s3, z) => (if ((((e == e2) && (s == s2)) && ((e == e3) && (s == s3)))) {
                              Ok(FPV(e, s, fp_fma(m, e, s, x, y, z)))
                            } else {
                              Stuck()
                            })
                          case _ => Stuck()
                        })
                      case _ => Stuck()
                    })
                  case _ => Stuck()
                })
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPMul(rm, lhs, rhs) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, lhs) match {
            case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
              case Ok(b) => fp_binary(FPMulOp(), m, a, b)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPDiv(rm, lhs, rhs) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, lhs) match {
            case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
              case Ok(b) => fp_binary(FPDivOp(), m, a, b)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPAbs(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case FPV(e, s, x) => Ok(FPV(e, s, fp_abs(e, s, x)))
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPMax(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_binary(FPMaxOp(), RNE(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPMin(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_binary(FPMinOp(), RNE(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPRound(rm, expr) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, expr) match {
            case Ok(a) => ((a) match {
              case FPV(e, s, x) => Ok(FPV(e, s, fp_round_integral(m, e, s, x)))
              case _ => Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Sqrt(rm, expr) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, expr) match {
            case Ok(a) => ((a) match {
              case FPV(e, s, x) => Ok(FPV(e, s, fp_sqrt(m, e, s, x)))
              case _ => Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPCast(e, s, rm, expr) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, expr) match {
            case Ok(a) => fp_cast(m, e, s, a) match {
              case Ok(x) => Ok(FPV(e, s, x))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPFromBinary(e, s, expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case BVV(_, w, x) => (if ((w == (e + s))) {
                Ok(FPV(e, s, fp_canonical(e, s, x)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPToBV(w, sg, rm, expr) =>
        eval_rm(v_P, guarded, fuel, env, rm) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, expr) match {
            case Ok(a) => ((a) match {
              case FPV(e, s, x) => {
                  val lo = (if (sg) {
                    (BigInt(0) - pow2((w - BigInt(1))))
                  } else {
                    BigInt(0)
                  })
                  val hi = (if (sg) {
                    (pow2((w - BigInt(1))) - BigInt(1))
                  } else {
                    (pow2(w) - BigInt(1))
                  })
                  Ok(bv(sg, w, fp_to_int(m, e, s, x, lo, hi)))
                }
              case _ => Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPToReal(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => ((a) match {
            case FPV(e, s, x) => (if ((fp_nan(e, s, x) || fp_inf(e, s, x))) {
                Stuck()
              } else {
                ((fp_rat(e, s, x)) match {
                  case Rat(n, d) => real(n, d)
                })
              })
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPLessThan(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_rel(FPLtRel(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPGreaterThan(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_rel(FPLtRel(), b, a)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPLessEquals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_rel(FPLeRel(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPGreaterEquals(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => fp_rel(FPLeRel(), b, a)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsZero(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(ZeroClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsInfinite(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(InfiniteClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsNaN(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(NaNClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsNegative(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(NegativeClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsPositive(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(PositiveClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsNormal(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(NormalClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FPIsSubnormal(expr) =>
        eval(v_P, guarded, fuel, env, expr) match {
          case Ok(a) => fp_class(SubnormalClass(), a)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Tuple(es) =>
        eval_list(v_P, guarded, fuel, env, es) match {
          case Ok(vs) => Ok(TupleV(vs))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case TupleSelect(tuple, i) =>
        eval(v_P, guarded, fuel, env, tuple) match {
          case Ok(t) => ((t) match {
            case TupleV(vs) => nth(vs, i)
            case _ => Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FiniteSet(es, base) =>
        eval_list(v_P, guarded, fuel, env, es) match {
          case Ok(vs) => set_insert_all(v_P, fuel, Nil(), vs) match {
            case Ok(xs) => Ok(SetV(resolve(env_types(env), base), xs))
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SetAdd(set, elem) =>
        eval_set(v_P, guarded, fuel, env, set) match {
          case Ok(s) => eval(v_P, guarded, fuel, env, elem) match {
            case Ok(v) => set_insert(v_P, fuel, set_elems(s), v) match {
              case Ok(ys) => Ok(set_with(s, ys))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case ElementOfSet(elem, set) =>
        eval(v_P, guarded, fuel, env, elem) match {
          case Ok(v) => eval_set(v_P, guarded, fuel, env, set) match {
            case Ok(s) => set_contains(v_P, fuel, set_elems(s), v) match {
              case Ok(in) => Ok(BoolV(in))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SubsetOf(lhs, rhs) =>
        eval_set(v_P, guarded, fuel, env, lhs) match {
          case Ok(s) => eval_set(v_P, guarded, fuel, env, rhs) match {
            case Ok(u) => subset(v_P, fuel, set_elems(s), set_elems(u)) match {
              case Ok(sub) => Ok(BoolV(sub))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SetIntersection(lhs, rhs) =>
        eval_set(v_P, guarded, fuel, env, lhs) match {
          case Ok(s) => eval_set(v_P, guarded, fuel, env, rhs) match {
            case Ok(u) => set_filter(v_P, fuel, set_elems(s), set_elems(u), true) match {
              case Ok(zs) => Ok(set_with(s, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SetUnion(lhs, rhs) =>
        eval_set(v_P, guarded, fuel, env, lhs) match {
          case Ok(s) => eval_set(v_P, guarded, fuel, env, rhs) match {
            case Ok(u) => set_insert_all(v_P, fuel, set_elems(s), set_elems(u)) match {
              case Ok(zs) => Ok(set_with(s, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SetDifference(lhs, rhs) =>
        eval_set(v_P, guarded, fuel, env, lhs) match {
          case Ok(s) => eval_set(v_P, guarded, fuel, env, rhs) match {
            case Ok(u) => set_filter(v_P, fuel, set_elems(s), set_elems(u), false) match {
              case Ok(zs) => Ok(set_with(s, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FiniteBag(es, base) =>
        eval_bag_entries(v_P, guarded, fuel, env, Nil(), es) match {
          case Ok(xs) => Ok(BagV(resolve(env_types(env), base), xs))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BagAdd(bag, elem) =>
        eval_bag(v_P, guarded, fuel, env, bag) match {
          case Ok(b) => eval(v_P, guarded, fuel, env, elem) match {
            case Ok(v) => bag_get(v_P, fuel, bag_entries(b), v) match {
              case Ok(n) => bag_set(v_P, fuel, bag_entries(b), v, (n + BigInt(1))) match {
                case Ok(ys) => Ok(bag_with(b, ys))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case MultiplicityInBag(elem, bag) =>
        eval(v_P, guarded, fuel, env, elem) match {
          case Ok(v) => eval_bag(v_P, guarded, fuel, env, bag) match {
            case Ok(b) => bag_get(v_P, fuel, bag_entries(b), v) match {
              case Ok(n) => Ok(IntV(n))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BagIntersection(lhs, rhs) =>
        eval_bag(v_P, guarded, fuel, env, lhs) match {
          case Ok(b) => eval_bag(v_P, guarded, fuel, env, rhs) match {
            case Ok(c) => bag_merge(v_P, fuel, IntersectionOp(), Nil(), bag_entries(b), bag_entries(c)) match {
              case Ok(zs) => Ok(bag_with(b, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BagUnion(lhs, rhs) =>
        eval_bag(v_P, guarded, fuel, env, lhs) match {
          case Ok(b) => eval_bag(v_P, guarded, fuel, env, rhs) match {
            case Ok(c) => bag_add_all(v_P, fuel, bag_entries(b), bag_entries(c)) match {
              case Ok(zs) => Ok(bag_with(b, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case BagDifference(lhs, rhs) =>
        eval_bag(v_P, guarded, fuel, env, lhs) match {
          case Ok(b) => eval_bag(v_P, guarded, fuel, env, rhs) match {
            case Ok(c) => bag_merge(v_P, fuel, DifferenceOp(), Nil(), bag_entries(b), bag_entries(c)) match {
              case Ok(zs) => Ok(bag_with(b, zs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FiniteMap(pairs, default, kt, vt) =>
        eval_map_entries(v_P, guarded, fuel, env, Nil(), pairs) match {
          case Ok(xs) => eval(v_P, guarded, fuel, env, default) match {
            case Ok(d) => Ok(MapV(resolve(env_types(env), kt), resolve(env_types(env), vt), xs, d))
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case MapApply(map, key) =>
        eval(v_P, guarded, fuel, env, map) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, key) match {
            case Ok(k) => ((m) match {
              case MapV(_, _, xs, d) => map_get(v_P, fuel, xs, k, d)
              case _ => Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case MapUpdated(map, key, value) =>
        eval(v_P, guarded, fuel, env, map) match {
          case Ok(m) => eval(v_P, guarded, fuel, env, key) match {
            case Ok(k) => eval(v_P, guarded, fuel, env, value) match {
              case Ok(v) => ((m) match {
                case MapV(kt, vt, xs, d) => map_put(v_P, fuel, xs, k, v) match {
                    case Ok(ys) => Ok(MapV(kt, vt, ys, d))
                    case Stuck() => Stuck()
                    case OutOfFuel() => OutOfFuel()
                  }
                case _ => Stuck()
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case MapMerge(mask, map1, map2) =>
        eval_set(v_P, guarded, fuel, env, mask) match {
          case Ok(ks) => eval(v_P, guarded, fuel, env, map1) match {
            case Ok(m1) => eval(v_P, guarded, fuel, env, map2) match {
              case Ok(m2) => ((m1) match {
                case MapV(_, _, xs, d1) => ((m2) match {
                    case MapV(kt, vt, ys, d2) => map_without(v_P, fuel, ys, set_elems(ks)) match {
                        case Ok(rest) => map_take(v_P, fuel, rest, set_elems(ks), xs, d1) match {
                          case Ok(zs) => Ok(MapV(kt, vt, zs, d2))
                          case Stuck() => Stuck()
                          case OutOfFuel() => OutOfFuel()
                        }
                        case Stuck() => Stuck()
                        case OutOfFuel() => OutOfFuel()
                      }
                    case _ => Stuck()
                  })
                case _ => Stuck()
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case PropAnd(exprs) =>
        Ok(PropV(e, capture(env, e)))
      case PropOr(exprs) =>
        Ok(PropV(e, capture(env, e)))
      case PropImplies(lhs, rhs) =>
        Ok(PropV(e, capture(env, e)))
      case PropNot(expr) =>
        Ok(PropV(e, capture(env, e)))
      case PropEquals(lhs, rhs) =>
        Ok(PropV(e, capture(env, e)))
      case PropIf(cond, thenn, elze) =>
        Ok(PropV(e, capture(env, e)))
      case PropAssume(pred, body) =>
        (if (guarded) {
          (if (assumption_holds(v_P, capture(env, pred), pred)) {
            eval(v_P, guarded, fuel, env, body)
          } else {
            (if (assumption_fails(v_P, capture(env, pred), pred)) {
              Stuck()
            } else {
              OutOfFuel()
            })
          })
        } else {
          eval(v_P, guarded, fuel, env, body)
        })
      case ExtEquals(lhs, rhs) =>
        Ok(PropV(e, capture(env, e)))
      case ExtElementOfSet(elem, set) =>
        Ok(PropV(e, capture(env, e)))
      case ExtSubsetOf(lhs, rhs) =>
        Ok(PropV(e, capture(env, e)))
      case NoTree() =>
        Stuck()
      case Choose(res, tps, args, tpe, pred) =>
        eval_list(v_P, guarded, fuel, env, args) match {
          case Ok(vs) => (if ((fuel <= BigInt(0))) {
            OutOfFuel()
          } else {
            ((v_P) match {
              case Program(_, _, _, is, _, _) => lookup_interpretation(is, res, erase_all(resolve_all(env_types(env), tps))) match {
                  case Ok(i) => ((i) match {
                    case Interpretation(_, _, params, body) => bind_all(params, vs) match {
                        case Ok(bs) => eval(v_P, guarded, (fuel - BigInt(1)), Env(Nil(), bs), body) match {
                          case Ok(v) => eval_bool(v_P, guarded, fuel, env_bind(env, res, v), pred) match {
                            case Ok(b) => (if (b) {
                              Ok(v)
                            } else {
                              Stuck()
                            })
                            case Stuck() => Stuck()
                            case OutOfFuel() => OutOfFuel()
                          }
                          case Stuck() => Stuck()
                          case OutOfFuel() => OutOfFuel()
                        }
                        case Stuck() => Stuck()
                        case OutOfFuel() => OutOfFuel()
                      }
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
            })
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Require(pred, body) =>
        eval_bool(v_P, guarded, fuel, env, pred) match {
          case Ok(b) => (if (b) {
            eval(v_P, guarded, fuel, env, body)
          } else {
            Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Annotated(body) =>
        eval(v_P, guarded, fuel, env, body)
      case Ensuring(body, res, post) =>
        eval(v_P, guarded, fuel, env, body) match {
          case Ok(v) => eval_bool(v_P, guarded, fuel, env_bind(env, res, v), post) match {
            case Ok(b) => (if (b) {
              Ok(v)
            } else {
              Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Assert(pred, body) =>
        eval_bool(v_P, guarded, fuel, env, pred) match {
          case Ok(b) => (if (b) {
            eval(v_P, guarded, fuel, env, body)
          } else {
            Stuck()
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case MatchExpr(scrutinee, cases) =>
        eval(v_P, guarded, fuel, env, scrutinee) match {
          case Ok(v) => eval_cases(v_P, guarded, fuel, env, v, cases, Stuck())
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Passes(in, out, cases) =>
        eval(v_P, guarded, fuel, env, out) match {
          case Ok(o) => eval(v_P, guarded, fuel, env, in) match {
            case Ok(v) => eval_cases(v_P, guarded, fuel, env, v, cases, Ok(o)) match {
              case Ok(r) => value_eq(v_P, fuel, o, r) match {
                case Ok(same) => Ok(BoolV(same))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case JVMDivision(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => (if (zero_divisor(b)) {
              Stuck()
            } else {
              ((a) match {
                case IntV(x) => ((b) match {
                    case IntV(y) => Ok(IntV(tdiv(x, y)))
                    case _ => Stuck()
                  })
                case _ => arith_div(a, b)
              })
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case JVMRemainder(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => (if (zero_divisor(b)) {
              Stuck()
            } else {
              ((a) match {
                case IntV(x) => ((b) match {
                    case IntV(y) => Ok(IntV(trem(x, y)))
                    case _ => Stuck()
                  })
                case _ => arith_rem(a, b)
              })
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case JVMShiftLeft(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => jvm_shift(ShiftLeftOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case JVMAShiftRight(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => jvm_shift(AShiftRightOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case JVMLShiftRight(lhs, rhs) =>
        eval(v_P, guarded, fuel, env, lhs) match {
          case Ok(a) => eval(v_P, guarded, fuel, env, rhs) match {
            case Ok(b) => jvm_shift(LShiftRightOp(), a, b)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case FiniteArray(elems) =>
        eval_list(v_P, guarded, fuel, env, elems) match {
          case Ok(vs) => Ok(ArrayV(vs))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case LargeArray(elems, default, size) =>
        eval_entries(v_P, guarded, fuel, env, elems) match {
          case Ok(es) => eval(v_P, guarded, fuel, env, default) match {
            case Ok(d) => eval_index(v_P, guarded, fuel, env, size) match {
              case Ok(n) => (if ((n < BigInt(0))) {
                Stuck()
              } else {
                Ok(ArrayV(array_fill(BigInt(0), n, d, es)))
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case ArraySelect(array, index) =>
        eval_array(v_P, guarded, fuel, env, array) match {
          case Ok(vs) => eval_index(v_P, guarded, fuel, env, index) match {
            case Ok(i) => array_get(vs, i)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case ArrayUpdated(array, index, value) =>
        eval_array(v_P, guarded, fuel, env, array) match {
          case Ok(vs) => eval_index(v_P, guarded, fuel, env, index) match {
            case Ok(i) => eval(v_P, guarded, fuel, env, value) match {
              case Ok(v) => array_set(vs, i, v) match {
                case Ok(ws) => Ok(ArrayV(ws))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case ArrayLength(array) =>
        eval_array(v_P, guarded, fuel, env, array) match {
          case Ok(vs) => Ok(bv(true, BigInt(32), values_length(vs)))
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case Decreases(body) =>
        eval(v_P, guarded, fuel, env, body)
      case Max(exprs) =>
        eval_list(v_P, guarded, fuel, env, exprs) match {
          case Ok(vs) => int_max(vs)
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      case SizedADT(c, tps, args, size) =>
        eval_list(v_P, guarded, fuel, env, args) match {
          case Ok(vs) => eval(v_P, guarded, fuel, env, size) match {
            case Ok(n) => construct(v_P, guarded, fuel, env, c, tps, vs)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
    }

    def eval_list(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, es: List[Expr]): Result[List[Value]] =
      ((es) match {
        case Nil() => Ok(Nil())
        case Cons(e, rest) => eval(v_P, guarded, fuel, env, e) match {
            case Ok(v) => eval_list(v_P, guarded, fuel, env, rest) match {
              case Ok(vs) => Ok(Cons(v, vs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def eval_int(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[BigInt] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case IntV(i) => Ok(i)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def eval_bool(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[Boolean] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case BoolV(b) => Ok(b)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def construct(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, c: Id, tps: List[Type], vs: List[Value]): Result[Value] =
      ((v_P) match {
        case Program(_, cs, ss, _, _, _) => lookup_ctor(cs, c) match {
            case Ok(k) => ((k) match {
              case Constructor(_, s, _) => lookup_sort(ss, s) match {
                  case Ok(srt) => ((srt) match {
                    case Sort(_, _, None(), _) => Ok(ADTV(c, erase_all(resolve_all(env_types(env), tps)), vs))
                    case Sort(_, _, Some(inv), _) => call(v_P, guarded, fuel, inv, tps, env_types(env), Cons(ADTV(c, erase_all(resolve_all(env_types(env), tps)), vs), Nil())) match {
                        case Ok(holds) => ((holds) match {
                          case BoolV(true) => Ok(ADTV(c, erase_all(resolve_all(env_types(env), tps)), vs))
                          case PropV(_, _) => Ok(ADTV(c, erase_all(resolve_all(env_types(env), tps)), vs))
                          case _ => Stuck()
                        })
                        case Stuck() => Stuck()
                        case OutOfFuel() => OutOfFuel()
                      }
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def value_eq(v_P: Program, fuel: BigInt, a: Value, b: Value): Result[Boolean] = a match {
      case IntV(_) =>
        ((b) match {
          case IntV(_) => Ok((a == b))
          case _ => Stuck()
        })
      case BoolV(_) =>
        ((b) match {
          case BoolV(_) => Ok((a == b))
          case _ => Stuck()
        })
      case UnitV() =>
        ((b) match {
          case UnitV() => Ok((a == b))
          case _ => Stuck()
        })
      case CharV(_) =>
        ((b) match {
          case CharV(_) => Ok((a == b))
          case _ => Stuck()
        })
      case RealV(_, _) =>
        ((b) match {
          case RealV(_, _) => Ok((a == b))
          case _ => Stuck()
        })
      case StringV(_) =>
        ((b) match {
          case StringV(_) => Ok((a == b))
          case _ => Stuck()
        })
      case BVV(_, _, _) =>
        ((b) match {
          case BVV(_, _, _) => Ok((a == b))
          case _ => Stuck()
        })
      case FPV(_, _, _) =>
        ((b) match {
          case FPV(_, _, _) => Ok((a == b))
          case _ => Stuck()
        })
      case RoundingModeV(_) =>
        ((b) match {
          case RoundingModeV(_) => Ok((a == b))
          case _ => Stuck()
        })
      case TupleV(xs) =>
        ((b) match {
          case TupleV(ys) => values_eq(v_P, fuel, xs, ys)
          case _ => Stuck()
        })
      case ClosureV(_, _, _) =>
        Stuck()
      case SetV(_, xs) =>
        ((b) match {
          case SetV(_, ys) => subset(v_P, fuel, xs, ys) match {
              case Ok(sub) => (if (sub) {
                subset(v_P, fuel, ys, xs)
              } else {
                Ok(false)
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          case _ => Stuck()
        })
      case BagV(_, xs) =>
        ((b) match {
          case BagV(_, ys) => sub_bag(v_P, fuel, xs, ys) match {
              case Ok(sub) => (if (sub) {
                sub_bag(v_P, fuel, ys, xs)
              } else {
                Ok(false)
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          case _ => Stuck()
        })
      case MapV(_, _, xs, d) =>
        ((b) match {
          case MapV(_, _, ys, e) => value_eq(v_P, fuel, d, e) match {
              case Ok(same) => (if (same) {
                same_entries(v_P, fuel, xs, xs, d, ys, e) match {
                  case Ok(l) => (if (l) {
                    same_entries(v_P, fuel, ys, xs, d, ys, e)
                  } else {
                    Ok(false)
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
              } else {
                Ok(false)
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          case _ => Stuck()
        })
      case ADTV(c, tps, xs) =>
        ((b) match {
          case ADTV(d, _, ys) => ((sort_equality(v_P, c)) match {
              case Some(f) => call(v_P, false, fuel, f, tps, Nil(), Cons(a, Cons(b, Nil()))) match {
                  case Ok(r) => ((r) match {
                    case BoolV(same) => Ok(same)
                    case _ => Stuck()
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
              case None() => (if ((c == d)) {
                  values_eq(v_P, fuel, xs, ys)
                } else {
                  Ok(false)
                })
            })
          case _ => Stuck()
        })
      case PropV(_, _) =>
        Stuck()
      case ArrayV(xs) =>
        ((b) match {
          case ArrayV(ys) => values_eq(v_P, fuel, xs, ys)
          case _ => Stuck()
        })
    }

    def sort_equality(v_P: Program, c: Id): Option[Id] =
      ((v_P) match {
        case Program(_, cs, ss, _, _, _) => ((lookup_ctor(cs, c)) match {
            case Ok(Constructor(_, s, _)) => ((lookup_sort(ss, s)) match {
                case Ok(Sort(_, _, _, eq)) => eq
                case _ => None()
              })
            case _ => None()
          })
      })

    def values_eq(v_P: Program, fuel: BigInt, xs: List[Value], ys: List[Value]): Result[Boolean] =
      ((xs) match {
        case Nil() => ((ys) match {
            case Nil() => Ok(true)
            case _ => Ok(false)
          })
        case Cons(x, xr) => ((ys) match {
            case Nil() => Ok(false)
            case Cons(y, yr) => value_eq(v_P, fuel, x, y) match {
                case Ok(same) => (if (same) {
                  values_eq(v_P, fuel, xr, yr)
                } else {
                  Ok(false)
                })
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
          })
      })

    def eval_and(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, es: List[Expr]): Result[Value] =
      ((es) match {
        case Nil() => Ok(BoolV(true))
        case Cons(e, rest) => eval_bool(v_P, guarded, fuel, env, e) match {
            case Ok(b) => (if (b) {
              eval_and(v_P, guarded, fuel, env, rest)
            } else {
              Ok(BoolV(false))
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def eval_or(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, es: List[Expr]): Result[Value] =
      ((es) match {
        case Nil() => Ok(BoolV(false))
        case Cons(e, rest) => eval_bool(v_P, guarded, fuel, env, e) match {
            case Ok(b) => (if (b) {
              Ok(BoolV(true))
            } else {
              eval_or(v_P, guarded, fuel, env, rest)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def apply(v_P: Program, guarded: Boolean, fuel: BigInt, f: Value, vs: List[Value]): Result[Value] =
      ((f) match {
        case ClosureV(params, body, Env(tys, vars)) => (if ((fuel <= BigInt(0))) {
            OutOfFuel()
          } else {
            bind_all(param_ids(params), vs) match {
              case Ok(bs) => eval(v_P, guarded, (fuel - BigInt(1)), Env(tys, append_env(bs, vars)), body)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          })
        case _ => Stuck()
      })

    def append_env(bs: List[Binding], env: List[Binding]): List[Binding] =
      ((bs) match {
        case Nil() => env
        case Cons(b, rest) => Cons(b, append_env(rest, env))
      })

    def nth(vs: List[Value], i: BigInt): Result[Value] =
      ((vs) match {
        case Nil() => Stuck()
        case Cons(v, rest) => (if ((i == BigInt(1))) {
            Ok(v)
          } else {
            nth(rest, (i - BigInt(1)))
          })
      })

    def abs(a: BigInt): BigInt =
      (if ((a < BigInt(0))) {
        (BigInt(0) - a)
      } else {
        a
      })

    def gcd(a: BigInt, b: BigInt): BigInt =
      (if ((b == BigInt(0))) {
        a
      } else {
        gcd(b, emod(a, b))
      })

    def pow2(n: BigInt): BigInt =
      (if ((n <= BigInt(0))) {
        BigInt(1)
      } else {
        (BigInt(2) * pow2((n - BigInt(1))))
      })

    def bit(a: BigInt): BigInt =
      emod(a, BigInt(2))

    def bit_and(a: BigInt, b: BigInt): BigInt =
      (if (((a <= BigInt(0)) || (b <= BigInt(0)))) {
        BigInt(0)
      } else {
        ((BigInt(2) * bit_and(ediv(a, BigInt(2)), ediv(b, BigInt(2)))) + (bit(a) * bit(b)))
      })

    def bit_or(a: BigInt, b: BigInt): BigInt =
      (if ((a <= BigInt(0))) {
        b
      } else {
        (if ((b <= BigInt(0))) {
          a
        } else {
          ((BigInt(2) * bit_or(ediv(a, BigInt(2)), ediv(b, BigInt(2)))) + ((bit(a) + bit(b)) - (bit(a) * bit(b))))
        })
      })

    def bit_xor(a: BigInt, b: BigInt): BigInt =
      (if ((a <= BigInt(0))) {
        b
      } else {
        (if ((b <= BigInt(0))) {
          a
        } else {
          ((BigInt(2) * bit_xor(ediv(a, BigInt(2)), ediv(b, BigInt(2)))) + emod((bit(a) + bit(b)), BigInt(2)))
        })
      })

    def tdiv(a: BigInt, b: BigInt): BigInt =
      (if ((BigInt(0) <= a)) {
        ediv(a, b)
      } else {
        (BigInt(0) - ediv((BigInt(0) - a), b))
      })

    def trem(a: BigInt, b: BigInt): BigInt =
      (a - (b * tdiv(a, b)))

    def real(n: BigInt, d: BigInt): Result[Value] =
      (if ((d == BigInt(0))) {
        Stuck()
      } else {
        {
          val g = gcd(abs(n), abs(d))
          val s = (if ((d < BigInt(0))) {
            (BigInt(0) - BigInt(1))
          } else {
            BigInt(1)
          })
          Ok(RealV((s * ediv(n, g)), (s * ediv(d, g))))
        }
      })

    def bv(s: Boolean, w: BigInt, x: BigInt): Value =
      BVV(s, w, emod(x, pow2(w)))

    def twos(w: BigInt, x: BigInt): BigInt =
      (if ((pow2((w - BigInt(1))) <= x)) {
        (x - pow2(w))
      } else {
        x
      })

    def bv_int(s: Boolean, w: BigInt, x: BigInt): BigInt =
      (if (s) {
        twos(w, x)
      } else {
        x
      })

    def same_bv(s: Boolean, w: BigInt, t: Boolean, v: BigInt): Boolean =
      ((s == t) && (w == v))

    def arith_plus(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => Ok(IntV((x + y)))
            case _ => Stuck()
          })
        case RealV(n, d) => ((b) match {
            case RealV(m, e) => real(((n * e) + (m * d)), (d * e))
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok(bv(s, w, (x + y)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_minus(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => Ok(IntV((x - y)))
            case _ => Stuck()
          })
        case RealV(n, d) => ((b) match {
            case RealV(m, e) => real(((n * e) - (m * d)), (d * e))
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok(bv(s, w, (x - y)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_times(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => Ok(IntV((x * y)))
            case _ => Stuck()
          })
        case RealV(n, d) => ((b) match {
            case RealV(m, e) => real((n * m), (d * e))
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok(bv(s, w, (x * y)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_div(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => (if ((y == BigInt(0))) {
                Stuck()
              } else {
                Ok(IntV(ediv(x, y)))
              })
            case _ => Stuck()
          })
        case RealV(n, d) => ((b) match {
            case RealV(m, e) => (if ((m == BigInt(0))) {
                Stuck()
              } else {
                real((n * e), (d * m))
              })
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                {
                  val i = bv_int(s, w, x)
                  val j = bv_int(s, w, y)
                  (if ((j == BigInt(0))) {
                    (if (s) {
                      Ok(bv(s, w, (if ((BigInt(0) <= i)) {
                        (BigInt(0) - BigInt(1))
                      } else {
                        BigInt(1)
                      })))
                    } else {
                      Ok(bv(s, w, (pow2(w) - BigInt(1))))
                    })
                  } else {
                    Ok(bv(s, w, tdiv(i, j)))
                  })
                }
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_rem(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => (if ((y == BigInt(0))) {
                Stuck()
              } else {
                Ok(IntV(emod(x, y)))
              })
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                {
                  val i = bv_int(s, w, x)
                  val j = bv_int(s, w, y)
                  (if ((j == BigInt(0))) {
                    Ok(a)
                  } else {
                    Ok(bv(s, w, trem(i, j)))
                  })
                }
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_mod(a: Value, b: Value): Result[Value] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => (if ((y == BigInt(0))) {
                Stuck()
              } else {
                Ok(IntV(emod(x, y)))
              })
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                {
                  val i = bv_int(s, w, x)
                  val j = bv_int(s, w, y)
                  (if ((j == BigInt(0))) {
                    Ok(a)
                  } else {
                    {
                      val r = emod(i, j)
                      Ok(bv(s, w, (if (((j < BigInt(0)) && !((r == BigInt(0))))) {
                        (r + j)
                      } else {
                        r
                      })))
                    }
                  })
                }
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_neg(a: Value): Result[Value] =
      ((a) match {
        case IntV(x) => Ok(IntV((BigInt(0) - x)))
        case RealV(n, d) => Ok(RealV((BigInt(0) - n), d))
        case BVV(s, w, x) => Ok(bv(s, w, (BigInt(0) - x)))
        case _ => Stuck()
      })

    def arith_lt(a: Value, b: Value): Result[Boolean] =
      ((a) match {
        case IntV(x) => ((b) match {
            case IntV(y) => Ok((x < y))
            case _ => Stuck()
          })
        case RealV(n, d) => ((b) match {
            case RealV(m, e) => Ok(((n * e) < (m * d)))
            case _ => Stuck()
          })
        case CharV(x) => ((b) match {
            case CharV(y) => Ok((x < y))
            case _ => Stuck()
          })
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok((bv_int(s, w, x) < bv_int(s, w, y)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def arith_le(a: Value, b: Value): Result[Boolean] =
      arith_lt(b, a) match {
        case Ok(lt) => Ok(!(lt))
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def shift_amount(w: BigInt, y: BigInt): BigInt =
      (if ((w <= y)) {
        w
      } else {
        y
      })

    def bit_op(op: BitOp, s: Boolean, w: BigInt, x: BigInt, y: BigInt): Value =
      {
        val k = pow2(shift_amount(w, y))
        ((op) match {
          case AndOp() => BVV(s, w, bit_and(x, y))
          case OrOp() => BVV(s, w, bit_or(x, y))
          case XorOp() => BVV(s, w, bit_xor(x, y))
          case ShiftLeftOp() => bv(s, w, (x * k))
          case AShiftRightOp() => bv(s, w, ediv(twos(w, x), k))
          case LShiftRightOp() => BVV(s, w, ediv(x, k))
        })
      }

    def bv_binary(op: BitOp, a: Value, b: Value): Result[Value] =
      ((a) match {
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok(bit_op(op, s, w, x, y))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def bv_cast(a: Value, v: BigInt): Result[Value] =
      ((a) match {
        case BVV(s, w, x) => Ok(bv(s, v, bv_int(s, w, x)))
        case _ => Stuck()
      })

    def rat_add(a: Rat, b: Rat): Rat =
      ((a) match {
        case Rat(n, d) => ((b) match {
            case Rat(m, k) => Rat(((n * k) + (m * d)), (d * k))
          })
      })

    def rat_mul(a: Rat, b: Rat): Rat =
      ((a) match {
        case Rat(n, d) => ((b) match {
            case Rat(m, k) => Rat((n * m), (d * k))
          })
      })

    def rat_div(a: Rat, b: Rat): Rat =
      ((a) match {
        case Rat(n, d) => ((b) match {
            case Rat(m, k) => (if ((m < BigInt(0))) {
                Rat((BigInt(0) - (n * k)), (BigInt(0) - (d * m)))
              } else {
                Rat((n * k), (d * m))
              })
          })
      })

    def rat_num(a: Rat): BigInt =
      ((a) match {
        case Rat(n, _) => n
      })

    def rat_cmp(a: Rat, b: Rat): BigInt =
      ((a) match {
        case Rat(n, d) => ((b) match {
            case Rat(m, k) => (if (((n * k) < (m * d))) {
                (BigInt(0) - BigInt(1))
              } else {
                (if (((n * k) == (m * d))) {
                  BigInt(0)
                } else {
                  BigInt(1)
                })
              })
          })
      })

    def bitlen(n: BigInt): BigInt =
      (if ((n <= BigInt(0))) {
        BigInt(0)
      } else {
        (BigInt(1) + bitlen(ediv(n, BigInt(2))))
      })

    def rat_ilog2(a: Rat): BigInt =
      ((a) match {
        case Rat(n, d) => {
            val k = (bitlen(n) - bitlen(d))
            (if ((k < BigInt(0))) {
              (if (((n * pow2((BigInt(0) - k))) < d)) {
                (k - BigInt(1))
              } else {
                k
              })
            } else {
              (if ((n < (d * pow2(k)))) {
                (k - BigInt(1))
              } else {
                k
              })
            })
          }
      })

    def isqrt_from(n: BigInt, x: BigInt): BigInt =
      {
        val y = ediv((x + ediv(n, x)), BigInt(2))
        (if (((BigInt(0) < y) && (y < x))) {
          isqrt_from(n, y)
        } else {
          x
        })
      }

    def isqrt(n: BigInt): BigInt =
      (if ((n <= BigInt(0))) {
        BigInt(0)
      } else {
        isqrt_from(n, pow2(ediv((bitlen(n) + BigInt(1)), BigInt(2))))
      })

    def fp_bias(e: BigInt): BigInt =
      (pow2((e - BigInt(1))) - BigInt(1))

    def fp_max_exp(e: BigInt): BigInt =
      (pow2(e) - BigInt(1))

    def fp_sign(e: BigInt, s: BigInt, x: BigInt): Boolean =
      (pow2(((e + s) - BigInt(1))) <= x)

    def fp_exp(e: BigInt, s: BigInt, x: BigInt): BigInt =
      emod(ediv(x, pow2((s - BigInt(1)))), pow2(e))

    def fp_frac(s: BigInt, x: BigInt): BigInt =
      emod(x, pow2((s - BigInt(1))))

    def fp_nan(e: BigInt, s: BigInt, x: BigInt): Boolean =
      ((fp_exp(e, s, x) == fp_max_exp(e)) && !((fp_frac(s, x) == BigInt(0))))

    def fp_inf(e: BigInt, s: BigInt, x: BigInt): Boolean =
      ((fp_exp(e, s, x) == fp_max_exp(e)) && (fp_frac(s, x) == BigInt(0)))

    def fp_zero(e: BigInt, s: BigInt, x: BigInt): Boolean =
      ((fp_exp(e, s, x) == BigInt(0)) && (fp_frac(s, x) == BigInt(0)))

    def fp_bits(e: BigInt, s: BigInt, neg: Boolean, be: BigInt, f: BigInt): BigInt =
      ((if (neg) {
        pow2(((e + s) - BigInt(1)))
      } else {
        BigInt(0)
      }) + ((be * pow2((s - BigInt(1)))) + f))

    def fp_nan_bits(e: BigInt, s: BigInt): BigInt =
      fp_bits(e, s, false, fp_max_exp(e), pow2((s - BigInt(2))))

    def fp_inf_bits(e: BigInt, s: BigInt, neg: Boolean): BigInt =
      fp_bits(e, s, neg, fp_max_exp(e), BigInt(0))

    def fp_zero_bits(e: BigInt, s: BigInt, neg: Boolean): BigInt =
      fp_bits(e, s, neg, BigInt(0), BigInt(0))

    def fp_canonical(e: BigInt, s: BigInt, x: BigInt): BigInt =
      (if (fp_nan(e, s, x)) {
        fp_nan_bits(e, s)
      } else {
        x
      })

    def fp_rat(e: BigInt, s: BigInt, x: BigInt): Rat =
      {
        val be = fp_exp(e, s, x)
        val f = fp_frac(s, x)
        {
          val m = (if ((be == BigInt(0))) {
            f
          } else {
            (f + pow2((s - BigInt(1))))
          })
          val k = (((if ((be == BigInt(0))) {
            BigInt(1)
          } else {
            be
          }) - fp_bias(e)) - (s - BigInt(1)))
          val sg = (if (fp_sign(e, s, x)) {
            (BigInt(0) - BigInt(1))
          } else {
            BigInt(1)
          })
          (if ((k < BigInt(0))) {
            Rat((sg * m), pow2((BigInt(0) - k)))
          } else {
            Rat((sg * (m * pow2(k))), BigInt(1))
          })
        }
      }

    def round_up(rm: RoundingMode, neg: Boolean, i: BigInt, c: BigInt, inexact: Boolean): Boolean =
      (if (!(inexact)) {
        false
      } else {
        ((rm) match {
          case RNE() => ((BigInt(0) < c) || ((c == BigInt(0)) && (emod(i, BigInt(2)) == BigInt(1))))
          case RNA() => (BigInt(0) <= c)
          case RTP() => !(neg)
          case RTN() => neg
          case RTZ() => false
        })
      })

    def sign_cmp(a: BigInt, b: BigInt): BigInt =
      (if ((a < b)) {
        (BigInt(0) - BigInt(1))
      } else {
        (if ((a == b)) {
          BigInt(0)
        } else {
          BigInt(1)
        })
      })

    def fp_overflow(rm: RoundingMode, e: BigInt, s: BigInt, neg: Boolean): BigInt =
      (if (((rm) match {
        case RNE() => true
        case RNA() => true
        case RTP() => !(neg)
        case RTN() => neg
        case RTZ() => false
      })) {
        fp_inf_bits(e, s, neg)
      } else {
        fp_bits(e, s, neg, (fp_max_exp(e) - BigInt(1)), (pow2((s - BigInt(1))) - BigInt(1)))
      })

    def fp_pack(rm: RoundingMode, e: BigInt, s: BigInt, neg: Boolean, qe: BigInt, m: BigInt): BigInt =
      {
        val carry = (m == pow2(s))
        {
          val m2 = (if (carry) {
            pow2((s - BigInt(1)))
          } else {
            m
          })
          val qe2 = (if (carry) {
            (qe + BigInt(1))
          } else {
            qe
          })
          (if ((m2 == BigInt(0))) {
            fp_zero_bits(e, s, neg)
          } else {
            (if ((m2 < pow2((s - BigInt(1))))) {
              fp_bits(e, s, neg, BigInt(0), m2)
            } else {
              {
                val be = ((qe2 + (s - BigInt(1))) + fp_bias(e))
                (if ((fp_max_exp(e) <= be)) {
                  fp_overflow(rm, e, s, neg)
                } else {
                  fp_bits(e, s, neg, be, (m2 - pow2((s - BigInt(1)))))
                })
              }
            })
          })
        }
      }

    def scaled(n: BigInt, d: BigInt, p: BigInt): Rat =
      (if ((p < BigInt(0))) {
        Rat(n, (d * pow2((BigInt(0) - p))))
      } else {
        Rat((n * pow2(p)), d)
      })

    def fp_round(rm: RoundingMode, e: BigInt, s: BigInt, q: Rat): BigInt =
      ((q) match {
        case Rat(n, d) => {
            val neg = (n < BigInt(0))
            {
              val a = Rat(abs(n), d)
              val emin = (BigInt(1) - fp_bias(e))
              {
                val k = rat_ilog2(a)
                {
                  val qe = ((if ((k < emin)) {
                    emin
                  } else {
                    k
                  }) - (s - BigInt(1)))
                  ((scaled(abs(n), d, (BigInt(0) - qe))) match {
                    case Rat(sn, sd) => {
                        val i = ediv(sn, sd)
                        val r = emod(sn, sd)
                        fp_pack(rm, e, s, neg, qe, (i + (if (round_up(rm, neg, i, sign_cmp((BigInt(2) * r), sd), !((r == BigInt(0))))) {
                          BigInt(1)
                        } else {
                          BigInt(0)
                        })))
                      }
                  })
                }
              }
            }
          }
      })

    def fp_of_rat(rm: RoundingMode, e: BigInt, s: BigInt, q: Rat): BigInt =
      (if ((rat_num(q) == BigInt(0))) {
        fp_zero_bits(e, s, false)
      } else {
        fp_round(rm, e, s, q)
      })

    def round_rat_int(rm: RoundingMode, q: Rat): BigInt =
      ((q) match {
        case Rat(n, d) => {
            val neg = (n < BigInt(0))
            {
              val i = ediv(abs(n), d)
              val r = emod(abs(n), d)
              {
                val m = (i + (if (round_up(rm, neg, i, sign_cmp((BigInt(2) * r), d), !((r == BigInt(0))))) {
                  BigInt(1)
                } else {
                  BigInt(0)
                }))
                (if (neg) {
                  (BigInt(0) - m)
                } else {
                  m
                })
              }
            }
          }
      })

    def is_rtn(rm: RoundingMode): Boolean =
      ((rm) match {
        case RTN() => true
        case _ => false
      })

    def fp_add(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, y: BigInt): BigInt =
      (if ((fp_nan(e, s, x) || fp_nan(e, s, y))) {
        fp_nan_bits(e, s)
      } else {
        (if (fp_inf(e, s, x)) {
          (if ((fp_inf(e, s, y) && !((fp_sign(e, s, x) == fp_sign(e, s, y))))) {
            fp_nan_bits(e, s)
          } else {
            x
          })
        } else {
          (if (fp_inf(e, s, y)) {
            y
          } else {
            {
              val q = rat_add(fp_rat(e, s, x), fp_rat(e, s, y))
              (if ((rat_num(q) == BigInt(0))) {
                (if (((fp_zero(e, s, x) && fp_zero(e, s, y)) && (fp_sign(e, s, x) == fp_sign(e, s, y)))) {
                  x
                } else {
                  fp_zero_bits(e, s, is_rtn(rm))
                })
              } else {
                fp_round(rm, e, s, q)
              })
            }
          })
        })
      })

    def fp_neg(e: BigInt, s: BigInt, x: BigInt): BigInt =
      (if (fp_nan(e, s, x)) {
        fp_nan_bits(e, s)
      } else {
        (if (fp_sign(e, s, x)) {
          (x - pow2(((e + s) - BigInt(1))))
        } else {
          (x + pow2(((e + s) - BigInt(1))))
        })
      })

    def fp_abs(e: BigInt, s: BigInt, x: BigInt): BigInt =
      (if (fp_sign(e, s, x)) {
        fp_neg(e, s, x)
      } else {
        fp_canonical(e, s, x)
      })

    def fp_mul(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, y: BigInt): BigInt =
      {
        val neg = !((fp_sign(e, s, x) == fp_sign(e, s, y)))
        (if ((fp_nan(e, s, x) || fp_nan(e, s, y))) {
          fp_nan_bits(e, s)
        } else {
          (if ((fp_inf(e, s, x) || fp_inf(e, s, y))) {
            (if ((fp_zero(e, s, x) || fp_zero(e, s, y))) {
              fp_nan_bits(e, s)
            } else {
              fp_inf_bits(e, s, neg)
            })
          } else {
            (if ((fp_zero(e, s, x) || fp_zero(e, s, y))) {
              fp_zero_bits(e, s, neg)
            } else {
              fp_round(rm, e, s, rat_mul(fp_rat(e, s, x), fp_rat(e, s, y)))
            })
          })
        })
      }

    def fp_div(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, y: BigInt): BigInt =
      {
        val neg = !((fp_sign(e, s, x) == fp_sign(e, s, y)))
        (if (((fp_nan(e, s, x) || fp_nan(e, s, y)) || ((fp_inf(e, s, x) && fp_inf(e, s, y)) || (fp_zero(e, s, x) && fp_zero(e, s, y))))) {
          fp_nan_bits(e, s)
        } else {
          (if (fp_inf(e, s, x)) {
            fp_inf_bits(e, s, neg)
          } else {
            (if (fp_inf(e, s, y)) {
              fp_zero_bits(e, s, neg)
            } else {
              (if (fp_zero(e, s, y)) {
                fp_inf_bits(e, s, neg)
              } else {
                (if (fp_zero(e, s, x)) {
                  fp_zero_bits(e, s, neg)
                } else {
                  fp_round(rm, e, s, rat_div(fp_rat(e, s, x), fp_rat(e, s, y)))
                })
              })
            })
          })
        })
      }

    def fp_fma(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, y: BigInt, z: BigInt): BigInt =
      {
        val neg = !((fp_sign(e, s, x) == fp_sign(e, s, y)))
        (if (((fp_nan(e, s, x) || fp_nan(e, s, y)) || fp_nan(e, s, z))) {
          fp_nan_bits(e, s)
        } else {
          (if ((fp_inf(e, s, x) || fp_inf(e, s, y))) {
            (if (((fp_zero(e, s, x) || fp_zero(e, s, y)) || (fp_inf(e, s, z) && !((fp_sign(e, s, z) == neg))))) {
              fp_nan_bits(e, s)
            } else {
              fp_inf_bits(e, s, neg)
            })
          } else {
            (if (fp_inf(e, s, z)) {
              z
            } else {
              {
                val q = rat_add(rat_mul(fp_rat(e, s, x), fp_rat(e, s, y)), fp_rat(e, s, z))
                (if ((rat_num(q) == BigInt(0))) {
                  (if (((fp_zero(e, s, x) || fp_zero(e, s, y)) && (fp_zero(e, s, z) && (fp_sign(e, s, z) == neg)))) {
                    z
                  } else {
                    fp_zero_bits(e, s, is_rtn(rm))
                  })
                } else {
                  fp_round(rm, e, s, q)
                })
              }
            })
          })
        })
      }

    def fp_sqrt(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt): BigInt =
      (if (fp_nan(e, s, x)) {
        fp_nan_bits(e, s)
      } else {
        (if (fp_zero(e, s, x)) {
          x
        } else {
          (if (fp_sign(e, s, x)) {
            fp_nan_bits(e, s)
          } else {
            (if (fp_inf(e, s, x)) {
              x
            } else {
              ((fp_rat(e, s, x)) match {
                case Rat(n, d) => {
                    val k = ediv(rat_ilog2(Rat(n, d)), BigInt(2))
                    val emin = (BigInt(1) - fp_bias(e))
                    {
                      val qe = ((if ((k < emin)) {
                        emin
                      } else {
                        k
                      }) - (s - BigInt(1)))
                      ((scaled(n, d, (BigInt(2) - (BigInt(2) * qe)))) match {
                        case Rat(sn, sd) => {
                            val m = ediv(sn, sd)
                            val exact = (emod(sn, sd) == BigInt(0))
                            {
                              val t = isqrt(m)
                              {
                                val i = ediv(t, BigInt(2))
                                val half = (emod(t, BigInt(2)) == BigInt(1))
                                val sticky = (!(exact) || !(((t * t) == m)))
                                {
                                  val c = (if (half) {
                                    (if (sticky) {
                                      BigInt(1)
                                    } else {
                                      BigInt(0)
                                    })
                                  } else {
                                    (BigInt(0) - BigInt(1))
                                  })
                                  fp_pack(rm, e, s, false, qe, (i + (if (round_up(rm, false, i, c, (half || sticky))) {
                                    BigInt(1)
                                  } else {
                                    BigInt(0)
                                  })))
                                }
                              }
                            }
                          }
                      })
                    }
                  }
              })
            })
          })
        })
      })

    def fp_round_integral(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt): BigInt =
      (if (((fp_nan(e, s, x) || fp_inf(e, s, x)) || fp_zero(e, s, x))) {
        fp_canonical(e, s, x)
      } else {
        {
          val m = round_rat_int(rm, fp_rat(e, s, x))
          (if ((m == BigInt(0))) {
            fp_zero_bits(e, s, fp_sign(e, s, x))
          } else {
            fp_round(rm, e, s, Rat(m, BigInt(1)))
          })
        }
      })

    def fp_cmp(e: BigInt, s: BigInt, x: BigInt, y: BigInt): BigInt =
      (if (fp_inf(e, s, x)) {
        (if ((fp_inf(e, s, y) && (fp_sign(e, s, x) == fp_sign(e, s, y)))) {
          BigInt(0)
        } else {
          (if (fp_sign(e, s, x)) {
            (BigInt(0) - BigInt(1))
          } else {
            BigInt(1)
          })
        })
      } else {
        (if (fp_inf(e, s, y)) {
          (if (fp_sign(e, s, y)) {
            BigInt(1)
          } else {
            (BigInt(0) - BigInt(1))
          })
        } else {
          rat_cmp(fp_rat(e, s, x), fp_rat(e, s, y))
        })
      })

    def fp_max(e: BigInt, s: BigInt, x: BigInt, y: BigInt, max: Boolean): BigInt =
      (if (fp_nan(e, s, x)) {
        fp_canonical(e, s, y)
      } else {
        (if (fp_nan(e, s, y)) {
          x
        } else {
          (if ((fp_zero(e, s, x) && fp_zero(e, s, y))) {
            (if ((max == fp_sign(e, s, x))) {
              y
            } else {
              x
            })
          } else {
            (if ((max == (fp_cmp(e, s, x, y) < BigInt(0)))) {
              y
            } else {
              x
            })
          })
        })
      })

    def fp_to_int(rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, lo: BigInt, hi: BigInt): BigInt =
      (if (fp_nan(e, s, x)) {
        BigInt(0)
      } else {
        (if (fp_inf(e, s, x)) {
          (if (fp_sign(e, s, x)) {
            lo
          } else {
            hi
          })
        } else {
          {
            val m = round_rat_int(rm, fp_rat(e, s, x))
            (if ((m < lo)) {
              lo
            } else {
              (if ((hi < m)) {
                hi
              } else {
                m
              })
            })
          }
        })
      })

    def fp_cast(rm: RoundingMode, e: BigInt, s: BigInt, v: Value): Result[BigInt] =
      ((v) match {
        case FPV(e2, s2, x) => (if (fp_nan(e2, s2, x)) {
            Ok(fp_nan_bits(e, s))
          } else {
            (if (fp_inf(e2, s2, x)) {
              Ok(fp_inf_bits(e, s, fp_sign(e2, s2, x)))
            } else {
              (if (fp_zero(e2, s2, x)) {
                Ok(fp_zero_bits(e, s, fp_sign(e2, s2, x)))
              } else {
                Ok(fp_round(rm, e, s, fp_rat(e2, s2, x)))
              })
            })
          })
        case BVV(sg, w, x) => Ok(fp_of_rat(rm, e, s, Rat(bv_int(sg, w, x), BigInt(1))))
        case RealV(n, d) => Ok(fp_of_rat(rm, e, s, Rat(n, d)))
        case _ => Stuck()
      })

    def eval_rm(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[RoundingMode] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case RoundingModeV(rm) => Ok(rm)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def fp_op(op: FPOp, rm: RoundingMode, e: BigInt, s: BigInt, x: BigInt, y: BigInt): BigInt =
      ((op) match {
        case FPAddOp() => fp_add(rm, e, s, x, y)
        case FPSubOp() => fp_add(rm, e, s, x, fp_neg(e, s, y))
        case FPMulOp() => fp_mul(rm, e, s, x, y)
        case FPDivOp() => fp_div(rm, e, s, x, y)
        case FPMinOp() => fp_max(e, s, x, y, false)
        case FPMaxOp() => fp_max(e, s, x, y, true)
      })

    def fp_binary(op: FPOp, rm: RoundingMode, a: Value, b: Value): Result[Value] =
      ((a) match {
        case FPV(e, s, x) => ((b) match {
            case FPV(e2, s2, y) => (if (((e == e2) && (s == s2))) {
                Ok(FPV(e, s, fp_op(op, rm, e, s, x, y)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def fp_rel(rel: FPRel, a: Value, b: Value): Result[Value] =
      ((a) match {
        case FPV(e, s, x) => ((b) match {
            case FPV(e2, s2, y) => (if (((e == e2) && (s == s2))) {
                (if ((fp_nan(e, s, x) || fp_nan(e, s, y))) {
                  Ok(BoolV(false))
                } else {
                  {
                    val c = fp_cmp(e, s, x, y)
                    ((rel) match {
                      case FPEqRel() => Ok(BoolV((c == BigInt(0))))
                      case FPLtRel() => Ok(BoolV((c < BigInt(0))))
                      case FPLeRel() => Ok(BoolV((c <= BigInt(0))))
                    })
                  }
                })
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def fp_class(k: FPClass, v: Value): Result[Value] =
      ((v) match {
        case FPV(e, s, x) => {
            val be = fp_exp(e, s, x)
            val nan = fp_nan(e, s, x)
            ((k) match {
              case ZeroClass() => Ok(BoolV(fp_zero(e, s, x)))
              case InfiniteClass() => Ok(BoolV(fp_inf(e, s, x)))
              case NaNClass() => Ok(BoolV(nan))
              case NegativeClass() => Ok(BoolV((!(nan) && fp_sign(e, s, x))))
              case PositiveClass() => Ok(BoolV((!(nan) && !(fp_sign(e, s, x)))))
              case NormalClass() => Ok(BoolV((!((be == BigInt(0))) && !((be == fp_max_exp(e))))))
              case SubnormalClass() => Ok(BoolV(((be == BigInt(0)) && !(fp_zero(e, s, x)))))
            })
          }
        case _ => Stuck()
      })

    def append_chars(xs: List[BigInt], ys: List[BigInt]): List[BigInt] =
      ((xs) match {
        case Nil() => ys
        case Cons(x, rest) => Cons(x, append_chars(rest, ys))
      })

    def length(xs: List[BigInt]): BigInt =
      ((xs) match {
        case Nil() => BigInt(0)
        case Cons(_, rest) => (BigInt(1) + length(rest))
      })

    def take(n: BigInt, xs: List[BigInt]): List[BigInt] =
      (if ((n <= BigInt(0))) {
        Nil()
      } else {
        ((xs) match {
          case Nil() => Nil()
          case Cons(x, rest) => Cons(x, take((n - BigInt(1)), rest))
        })
      })

    def drop(n: BigInt, xs: List[BigInt]): List[BigInt] =
      (if ((n <= BigInt(0))) {
        xs
      } else {
        ((xs) match {
          case Nil() => Nil()
          case Cons(_, rest) => drop((n - BigInt(1)), rest)
        })
      })

    def eval_string(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[List[BigInt]] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case StringV(cs) => Ok(cs)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def set_contains(v_P: Program, fuel: BigInt, xs: List[Value], v: Value): Result[Boolean] =
      ((xs) match {
        case Nil() => Ok(false)
        case Cons(x, rest) => value_eq(v_P, fuel, x, v) match {
            case Ok(same) => (if (same) {
              Ok(true)
            } else {
              set_contains(v_P, fuel, rest, v)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def has_closure(v: Value): Boolean =
      ((v) match {
        case ClosureV(_, _, _) => true
        case TupleV(xs) => any_has_closure(xs)
        case ADTV(_, _, xs) => any_has_closure(xs)
        case _ => false
      })

    def any_has_closure(xs: List[Value]): Boolean =
      ((xs) match {
        case Nil() => false
        case Cons(x, rest) => (has_closure(x) || any_has_closure(rest))
      })

    def set_insert(v_P: Program, fuel: BigInt, xs: List[Value], v: Value): Result[List[Value]] =
      (if (has_closure(v)) {
        Ok(Cons(v, xs))
      } else {
        set_contains(v_P, fuel, xs, v) match {
          case Ok(in) => (if (in) {
            Ok(xs)
          } else {
            Ok(Cons(v, xs))
          })
          case Stuck() => Stuck()
          case OutOfFuel() => OutOfFuel()
        }
      })

    def set_insert_all(v_P: Program, fuel: BigInt, xs: List[Value], vs: List[Value]): Result[List[Value]] =
      ((vs) match {
        case Nil() => Ok(xs)
        case Cons(v, rest) => set_insert(v_P, fuel, xs, v) match {
            case Ok(ys) => set_insert_all(v_P, fuel, ys, rest)
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def subset(v_P: Program, fuel: BigInt, xs: List[Value], ys: List[Value]): Result[Boolean] =
      ((xs) match {
        case Nil() => Ok(true)
        case Cons(x, rest) => set_contains(v_P, fuel, ys, x) match {
            case Ok(in) => (if (in) {
              subset(v_P, fuel, rest, ys)
            } else {
              Ok(false)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def set_filter(v_P: Program, fuel: BigInt, xs: List[Value], ys: List[Value], keep: Boolean): Result[List[Value]] =
      ((xs) match {
        case Nil() => Ok(Nil())
        case Cons(x, rest) => set_contains(v_P, fuel, ys, x) match {
            case Ok(in) => set_filter(v_P, fuel, rest, ys, keep) match {
              case Ok(zs) => (if ((in == keep)) {
                Ok(Cons(x, zs))
              } else {
                Ok(zs)
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def eval_set(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[Value] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case SetV(_, _) => Ok(v)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def set_elems(v: Value): List[Value] =
      ((v) match {
        case SetV(_, xs) => xs
        case _ => Nil()
      })

    def set_with(v: Value, xs: List[Value]): Value =
      ((v) match {
        case SetV(base, _) => SetV(base, xs)
        case _ => v
      })

    def bag_get(v_P: Program, fuel: BigInt, xs: List[BagEntry], v: Value): Result[BigInt] =
      ((xs) match {
        case Nil() => Ok(BigInt(0))
        case Cons(BagEntry(x, n), rest) => value_eq(v_P, fuel, x, v) match {
            case Ok(same) => (if (same) {
              Ok(n)
            } else {
              bag_get(v_P, fuel, rest, v)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def bag_remove(v_P: Program, fuel: BigInt, xs: List[BagEntry], v: Value): Result[List[BagEntry]] =
      ((xs) match {
        case Nil() => Ok(Nil())
        case Cons(BagEntry(x, n), rest) => value_eq(v_P, fuel, x, v) match {
            case Ok(same) => (if (same) {
              Ok(rest)
            } else {
              bag_remove(v_P, fuel, rest, v) match {
                case Ok(ys) => Ok(Cons(BagEntry(x, n), ys))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def bag_set(v_P: Program, fuel: BigInt, xs: List[BagEntry], v: Value, n: BigInt): Result[List[BagEntry]] =
      bag_remove(v_P, fuel, xs, v) match {
        case Ok(ys) => (if ((BigInt(0) < n)) {
          Ok(Cons(BagEntry(v, n), ys))
        } else {
          Ok(ys)
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def min(a: BigInt, b: BigInt): BigInt =
      (if ((a < b)) {
        a
      } else {
        b
      })

    def bag_combine(op: BagOp, a: BigInt, b: BigInt): BigInt =
      ((op) match {
        case IntersectionOp() => min(a, b)
        case UnionOp() => (a + b)
        case DifferenceOp() => (a - b)
      })

    def bag_merge(v_P: Program, fuel: BigInt, op: BagOp, acc: List[BagEntry], xs: List[BagEntry], ys: List[BagEntry]): Result[List[BagEntry]] =
      ((xs) match {
        case Nil() => Ok(acc)
        case Cons(BagEntry(x, n), rest) => bag_get(v_P, fuel, ys, x) match {
            case Ok(m) => bag_set(v_P, fuel, acc, x, bag_combine(op, n, m)) match {
              case Ok(acc2) => bag_merge(v_P, fuel, op, acc2, rest, ys)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def bag_add_all(v_P: Program, fuel: BigInt, acc: List[BagEntry], xs: List[BagEntry]): Result[List[BagEntry]] =
      ((xs) match {
        case Nil() => Ok(acc)
        case Cons(BagEntry(x, n), rest) => bag_get(v_P, fuel, acc, x) match {
            case Ok(m) => bag_set(v_P, fuel, acc, x, (m + n)) match {
              case Ok(acc2) => bag_add_all(v_P, fuel, acc2, rest)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def sub_bag(v_P: Program, fuel: BigInt, xs: List[BagEntry], ys: List[BagEntry]): Result[Boolean] =
      ((xs) match {
        case Nil() => Ok(true)
        case Cons(BagEntry(x, n), rest) => bag_get(v_P, fuel, ys, x) match {
            case Ok(m) => (if ((n == m)) {
              sub_bag(v_P, fuel, rest, ys)
            } else {
              Ok(false)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def eval_bag(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[Value] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(v) => ((v) match {
          case BagV(_, _) => Ok(v)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def bag_entries(v: Value): List[BagEntry] =
      ((v) match {
        case BagV(_, xs) => xs
        case _ => Nil()
      })

    def bag_with(v: Value, xs: List[BagEntry]): Value =
      ((v) match {
        case BagV(base, _) => BagV(base, xs)
        case _ => v
      })

    def eval_bag_entries(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, acc: List[BagEntry], es: List[ExprPair]): Result[List[BagEntry]] =
      ((es) match {
        case Nil() => Ok(acc)
        case Cons(ExprPair(k, c), rest) => eval(v_P, guarded, fuel, env, k) match {
            case Ok(v) => eval_int(v_P, guarded, fuel, env, c) match {
              case Ok(n) => bag_set(v_P, fuel, acc, v, n) match {
                case Ok(acc2) => eval_bag_entries(v_P, guarded, fuel, env, acc2, rest)
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def map_get(v_P: Program, fuel: BigInt, xs: List[MapEntry], k: Value, d: Value): Result[Value] =
      ((xs) match {
        case Nil() => Ok(d)
        case Cons(MapEntry(x, v), rest) => value_eq(v_P, fuel, x, k) match {
            case Ok(same) => (if (same) {
              Ok(v)
            } else {
              map_get(v_P, fuel, rest, k, d)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def map_remove(v_P: Program, fuel: BigInt, xs: List[MapEntry], k: Value): Result[List[MapEntry]] =
      ((xs) match {
        case Nil() => Ok(Nil())
        case Cons(MapEntry(x, v), rest) => value_eq(v_P, fuel, x, k) match {
            case Ok(same) => (if (same) {
              Ok(rest)
            } else {
              map_remove(v_P, fuel, rest, k) match {
                case Ok(ys) => Ok(Cons(MapEntry(x, v), ys))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def map_put(v_P: Program, fuel: BigInt, xs: List[MapEntry], k: Value, v: Value): Result[List[MapEntry]] =
      map_remove(v_P, fuel, xs, k) match {
        case Ok(ys) => Ok(Cons(MapEntry(k, v), ys))
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def same_entries(v_P: Program, fuel: BigInt, ks: List[MapEntry], xs: List[MapEntry], d: Value, ys: List[MapEntry], e: Value): Result[Boolean] =
      ((ks) match {
        case Nil() => Ok(true)
        case Cons(MapEntry(k, _), rest) => map_get(v_P, fuel, xs, k, d) match {
            case Ok(a) => map_get(v_P, fuel, ys, k, e) match {
              case Ok(b) => value_eq(v_P, fuel, a, b) match {
                case Ok(same) => (if (same) {
                  same_entries(v_P, fuel, rest, xs, d, ys, e)
                } else {
                  Ok(false)
                })
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def map_without(v_P: Program, fuel: BigInt, xs: List[MapEntry], ks: List[Value]): Result[List[MapEntry]] =
      ((xs) match {
        case Nil() => Ok(Nil())
        case Cons(MapEntry(k, v), rest) => set_contains(v_P, fuel, ks, k) match {
            case Ok(in) => map_without(v_P, fuel, rest, ks) match {
              case Ok(ys) => (if (in) {
                Ok(ys)
              } else {
                Ok(Cons(MapEntry(k, v), ys))
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def map_take(v_P: Program, fuel: BigInt, acc: List[MapEntry], ks: List[Value], xs: List[MapEntry], d: Value): Result[List[MapEntry]] =
      ((ks) match {
        case Nil() => Ok(acc)
        case Cons(k, rest) => map_get(v_P, fuel, xs, k, d) match {
            case Ok(v) => map_put(v_P, fuel, acc, k, v) match {
              case Ok(acc2) => map_take(v_P, fuel, acc2, rest, xs, d)
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def eval_map_entries(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, acc: List[MapEntry], es: List[ExprPair]): Result[List[MapEntry]] =
      ((es) match {
        case Nil() => Ok(acc)
        case Cons(ExprPair(k, v), rest) => eval(v_P, guarded, fuel, env, k) match {
            case Ok(kv) => eval(v_P, guarded, fuel, env, v) match {
              case Ok(vv) => map_put(v_P, fuel, acc, kv, vv) match {
                case Ok(acc2) => eval_map_entries(v_P, guarded, fuel, env, acc2, rest)
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def resolve(tenv: List[TypeBinding], t: Type): Type = t match {
      case IntegerType() =>
        t
      case BooleanType() =>
        t
      case UnitType() =>
        t
      case CharType() =>
        t
      case RealType() =>
        t
      case StringType() =>
        t
      case BVType(_, _) =>
        t
      case FPType(_, _) =>
        t
      case RoundingModeType() =>
        t
      case TypeParameter(x) =>
        ((lookup_type(tenv, x)) match {
          case Some(TypeBinding(_, u, uenv)) => resolve(uenv, u)
          case None() => t
        })
      case TupleType(ts) =>
        TupleType(resolve_all(tenv, ts))
      case SetType(u) =>
        SetType(resolve(tenv, u))
      case BagType(u) =>
        BagType(resolve(tenv, u))
      case MapType(u, w) =>
        MapType(resolve(tenv, u), resolve(tenv, w))
      case FunctionType(ts, u) =>
        FunctionType(resolve_all(tenv, ts), resolve(tenv, u))
      case ADTType(s, ts) =>
        ADTType(s, resolve_all(tenv, ts))
      case RefinementType(x, u, prop) =>
        RefinementType(x, resolve(tenv, u), prop)
      case PropType() =>
        t
      case PiType(ps, u) =>
        PiType(resolve_params(tenv, ps), resolve(tenv, u))
      case SigmaType(ps, u) =>
        SigmaType(resolve_params(tenv, ps), resolve(tenv, u))
      case ArrayType(base) =>
        ArrayType(resolve(tenv, base))
    }

    def resolve_params(tenv: List[TypeBinding], ps: List[Param]): List[Param] =
      ((ps) match {
        case Nil() => Nil()
        case Cons(Param(x, t), rest) => Cons(Param(x, resolve(tenv, t)), resolve_params(tenv, rest))
      })

    def resolve_all(tenv: List[TypeBinding], ts: List[Type]): List[Type] =
      ((ts) match {
        case Nil() => Nil()
        case Cons(t, rest) => Cons(resolve(tenv, t), resolve_all(tenv, rest))
      })

    def erase(t: Type): Type = t match {
      case IntegerType() =>
        t
      case BooleanType() =>
        t
      case UnitType() =>
        t
      case CharType() =>
        t
      case RealType() =>
        t
      case StringType() =>
        t
      case BVType(_, _) =>
        t
      case FPType(_, _) =>
        t
      case RoundingModeType() =>
        t
      case TypeParameter(_) =>
        t
      case TupleType(ts) =>
        TupleType(erase_all(ts))
      case SetType(u) =>
        SetType(erase(u))
      case BagType(u) =>
        BagType(erase(u))
      case MapType(u, w) =>
        MapType(erase(u), erase(w))
      case FunctionType(ts, u) =>
        FunctionType(erase_all(ts), erase(u))
      case ADTType(s, ts) =>
        ADTType(s, erase_all(ts))
      case RefinementType(_, u, _) =>
        erase(u)
      case PropType() =>
        t
      case PiType(ps, u) =>
        FunctionType(erase_params(ps), erase(u))
      case SigmaType(ps, u) =>
        TupleType(append_types(erase_params(ps), Cons(erase(u), Nil())))
      case ArrayType(base) =>
        ArrayType(erase(base))
    }

    def erase_all(ts: List[Type]): List[Type] =
      ((ts) match {
        case Nil() => Nil()
        case Cons(t, rest) => Cons(erase(t), erase_all(rest))
      })

    def erase_params(ps: List[Param]): List[Type] =
      ((ps) match {
        case Nil() => Nil()
        case Cons(Param(_, t), rest) => Cons(erase(t), erase_params(rest))
      })

    def append_types(ts: List[Type], us: List[Type]): List[Type] =
      ((ts) match {
        case Nil() => us
        case Cons(t, rest) => Cons(t, append_types(rest, us))
      })

    def lookup_interpretation(is: List[Interpretation], f: Id, tps: List[Type]): Result[Interpretation] =
      ((is) match {
        case Nil() => Stuck()
        case Cons(i, rest) => ((i) match {
            case Interpretation(g, us, _, _) => (if (((f == g) && (tps == us))) {
                Ok(i)
              } else {
                lookup_interpretation(rest, f, tps)
              })
          })
      })

    def prim_has_type(v: Value, t: Type): Boolean =
      ((t) match {
        case IntegerType() => ((v) match {
            case IntV(_) => true
            case _ => false
          })
        case BooleanType() => ((v) match {
            case BoolV(_) => true
            case _ => false
          })
        case UnitType() => ((v) match {
            case UnitV() => true
            case _ => false
          })
        case CharType() => ((v) match {
            case CharV(c) => ((BigInt(0) <= c) && (c < BigInt(65536)))
            case _ => false
          })
        case RealType() => ((v) match {
            case RealV(n, d) => ((BigInt(0) < d) && (gcd(abs(n), d) == BigInt(1)))
            case _ => false
          })
        case StringType() => ((v) match {
            case StringV(cs) => valid_chars(cs)
            case _ => false
          })
        case BVType(s, w) => ((v) match {
            case BVV(s2, w2, x) => (((s == s2) && (w == w2)) && ((BigInt(0) <= x) && (x < pow2(w))))
            case _ => false
          })
        case FPType(e, s) => ((v) match {
            case FPV(e2, s2, x) => (((e == e2) && (s == s2)) && (((BigInt(0) <= x) && (x < pow2((e + s)))) && (x == fp_canonical(e, s, x))))
            case _ => false
          })
        case RoundingModeType() => ((v) match {
            case RoundingModeV(_) => true
            case _ => false
          })
        case _ => false
      })

    /** `has-type` in the semantics, which quantifies over values: an oracle gives it. */
    def has_type(v_P: Program, env: Env, v: Value, t: Type): Boolean

    /** `holds` in the semantics, which quantifies over values: an oracle gives it. */
    def holds(v_P: Program, env: Env, prop: Expr): Boolean

    /** `invariant-holds` in the semantics, which quantifies over values: an oracle gives it. */
    def invariant_holds(v_P: Program, f: Id, args: List[Type], tenv: List[TypeBinding], v: Value): Boolean

    /** `function-has-type` in the semantics, which quantifies over values: an oracle gives it. */
    def function_has_type(v_P: Program, env: Env, f: Value, from: List[Type], to: Type): Boolean

    /** `pi-has-type` in the semantics, which quantifies over values: an oracle gives it. */
    def pi_has_type(v_P: Program, env: Env, f: Value, ps: List[Param], to: Type): Boolean

    /** `function-terminates` in the semantics, which quantifies over values: an oracle gives it. */
    def function_terminates(v_P: Program, env: Env, f: Value, from: List[Type]): Boolean

    /** `pi-terminates` in the semantics, which quantifies over values: an oracle gives it. */
    def pi_terminates(v_P: Program, env: Env, f: Value, ps: List[Param]): Boolean

    def sigma_has_type(v_P: Program, env: Env, vs: List[Value], ps: List[Param], to: Type): Boolean =
      ((ps) match {
        case Nil() => ((vs) match {
            case Cons(v, Nil()) => has_type(v_P, env, v, to)
            case _ => false
          })
        case Cons(Param(x, t), more) => ((vs) match {
            case Cons(v, rest) => (has_type(v_P, env, v, t) && sigma_has_type(v_P, env_bind(env, x, v), rest, more, to))
            case _ => false
          })
      })

    def param_types(ps: List[Param]): List[Type] =
      ((ps) match {
        case Nil() => Nil()
        case Cons(Param(_, t), rest) => Cons(t, param_types(rest))
      })

    def have_types(v_P: Program, env: Env, vs: List[Value], ts: List[Type]): Boolean =
      ((vs) match {
        case Nil() => ((ts) match {
            case Nil() => true
            case _ => false
          })
        case Cons(v, rest) => ((ts) match {
            case Nil() => false
            case Cons(t, more) => (has_type(v_P, env, v, t) && have_types(v_P, env, rest, more))
          })
      })

    def params_have_types(v_P: Program, env: Env, vs: List[Value], ps: List[Param]): Boolean =
      ((vs) match {
        case Nil() => ((ps) match {
            case Nil() => true
            case _ => false
          })
        case Cons(v, rest) => ((ps) match {
            case Nil() => false
            case Cons(Param(x, t), more) => (has_type(v_P, env, v, t) && params_have_types(v_P, env_bind(env, x, v), rest, more))
          })
      })

    def all_have_type(v_P: Program, env: Env, vs: List[Value], t: Type): Boolean =
      ((vs) match {
        case Nil() => true
        case Cons(v, rest) => (has_type(v_P, env, v, t) && all_have_type(v_P, env, rest, t))
      })

    def bag_has_type(v_P: Program, env: Env, xs: List[BagEntry], t: Type): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(BagEntry(x, n), rest) => (((BigInt(0) < n) && has_type(v_P, env, x, t)) && bag_has_type(v_P, env, rest, t))
      })

    def map_has_type(v_P: Program, env: Env, xs: List[MapEntry], t: Type, u: Type): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(MapEntry(k, v), rest) => ((has_type(v_P, env, k, t) && has_type(v_P, env, v, u)) && map_has_type(v_P, env, rest, t, u))
      })

    def valid_chars(cs: List[BigInt]): Boolean =
      ((cs) match {
        case Nil() => true
        case Cons(c, rest) => (((BigInt(0) <= c) && (c <= BigInt(196607))) && valid_chars(rest))
      })

    def distinct_values(v_P: Program, fuel: BigInt, xs: List[Value]): Result[Boolean] =
      ((xs) match {
        case Nil() => Ok(true)
        case Cons(x, rest) => (if (has_closure(x)) {
            distinct_values(v_P, fuel, rest)
          } else {
            set_contains(v_P, fuel, rest, x) match {
              case Ok(in) => (if (in) {
                Ok(false)
              } else {
                distinct_values(v_P, fuel, rest)
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          })
      })

    def bag_elems(xs: List[BagEntry]): List[Value] =
      ((xs) match {
        case Nil() => Nil()
        case Cons(BagEntry(x, _), rest) => Cons(x, bag_elems(rest))
      })

    def map_keys(xs: List[MapEntry]): List[Value] =
      ((xs) match {
        case Nil() => Nil()
        case Cons(MapEntry(k, _), rest) => Cons(k, map_keys(rest))
      })

    /** `has-shape` in the semantics, which quantifies over values: an oracle gives it. */
    def has_shape(v_P: Program, env: Env, v: Value, t: Type): Boolean

    /** `function-has-shape` in the semantics, which quantifies over values: an oracle gives it. */
    def function_has_shape(v_P: Program, env: Env, f: Value, from: List[Type], to: Type): Boolean

    def have_shapes(v_P: Program, env: Env, vs: List[Value], ts: List[Type]): Boolean =
      ((vs) match {
        case Nil() => ((ts) match {
            case Nil() => true
            case _ => false
          })
        case Cons(v, rest) => ((ts) match {
            case Nil() => false
            case Cons(t, more) => (has_shape(v_P, env, v, t) && have_shapes(v_P, env, rest, more))
          })
      })

    def all_have_shape(v_P: Program, env: Env, vs: List[Value], t: Type): Boolean =
      ((vs) match {
        case Nil() => true
        case Cons(v, rest) => (has_shape(v_P, env, v, t) && all_have_shape(v_P, env, rest, t))
      })

    def bag_has_shape(v_P: Program, env: Env, xs: List[BagEntry], t: Type): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(BagEntry(x, n), rest) => (((BigInt(0) < n) && has_shape(v_P, env, x, t)) && bag_has_shape(v_P, env, rest, t))
      })

    def map_has_shape(v_P: Program, env: Env, xs: List[MapEntry], t: Type, u: Type): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(MapEntry(k, v), rest) => ((has_shape(v_P, env, k, t) && has_shape(v_P, env, v, u)) && map_has_shape(v_P, env, rest, t, u))
      })

    def scalar_type(t: Type): Boolean =
      ((t) match {
        case IntegerType() => true
        case BooleanType() => true
        case UnitType() => true
        case CharType() => true
        case RealType() => true
        case StringType() => true
        case BVType(_, _) => true
        case FPType(_, _) => true
        case RoundingModeType() => true
        case _ => false
      })

    def scalar_1(a: Option[Type]): Option[Type] =
      ((a) match {
        case Some(t) => (if (scalar_type(t)) {
            Some(t)
          } else {
            None()
          })
        case None() => None()
      })

    def scalar_2(a: Option[Type], b: Option[Type]): Option[Type] =
      ((a) match {
        case Some(t) => ((b) match {
            case Some(u) => (if ((scalar_type(t) && (u == t))) {
                Some(t)
              } else {
                None()
              })
            case None() => None()
          })
        case None() => None()
      })

    def is_type(u: Type, a: Option[Type]): Boolean =
      ((a) match {
        case Some(t) => (t == u)
        case None() => false
      })

    def is_some_type(a: Option[Type]): Boolean =
      ((a) match {
        case Some(_) => true
        case None() => false
      })

    def erase_type(a: Option[Type]): Option[Type] =
      ((a) match {
        case Some(t) => Some(erase(t))
        case None() => None()
      })

    def ctx_type(ctx: List[Param], x: Id): Option[Type] =
      ((ctx) match {
        case Nil() => None()
        case Cons(Param(y, t), rest) => (if ((x == y)) {
            Some(t)
          } else {
            ctx_type(rest, x)
          })
      })

    def zip_params(xs: List[Id], ts: List[Type]): List[Param] =
      ((xs) match {
        case Nil() => Nil()
        case Cons(x, rest) => ((ts) match {
            case Nil() => Nil()
            case Cons(t, more) => Cons(Param(x, t), zip_params(rest, more))
          })
      })

    def append_params(ps: List[Param], qs: List[Param]): List[Param] =
      ((ps) match {
        case Nil() => qs
        case Cons(p, rest) => Cons(p, append_params(rest, qs))
      })

    def subst_type(s: List[Param], t: Type): Type = t match {
      case IntegerType() =>
        IntegerType()
      case BooleanType() =>
        BooleanType()
      case UnitType() =>
        UnitType()
      case CharType() =>
        CharType()
      case RealType() =>
        RealType()
      case StringType() =>
        StringType()
      case BVType(sg, w) =>
        BVType(sg, w)
      case FPType(ex, m) =>
        FPType(ex, m)
      case RoundingModeType() =>
        RoundingModeType()
      case TypeParameter(x) =>
        ((ctx_type(s, x)) match {
          case Some(u) => u
          case None() => TypeParameter(x)
        })
      case TupleType(ts) =>
        TupleType(subst_types(s, ts))
      case SetType(u) =>
        SetType(subst_type(s, u))
      case BagType(u) =>
        BagType(subst_type(s, u))
      case MapType(u, w) =>
        MapType(subst_type(s, u), subst_type(s, w))
      case FunctionType(ts, u) =>
        FunctionType(subst_types(s, ts), subst_type(s, u))
      case ADTType(srt, ts) =>
        ADTType(srt, subst_types(s, ts))
      case RefinementType(_, u, _) =>
        subst_type(s, u)
      case PropType() =>
        PropType()
      case PiType(ps, u) =>
        FunctionType(subst_params(s, ps), subst_type(s, u))
      case SigmaType(ps, u) =>
        TupleType(append_types(subst_params(s, ps), Cons(subst_type(s, u), Nil())))
      case ArrayType(base) =>
        ArrayType(subst_type(s, base))
    }

    def subst_types(s: List[Param], ts: List[Type]): List[Type] =
      ((ts) match {
        case Nil() => Nil()
        case Cons(t, rest) => Cons(subst_type(s, t), subst_types(s, rest))
      })

    def subst_params(s: List[Param], ps: List[Param]): List[Type] =
      ((ps) match {
        case Nil() => Nil()
        case Cons(Param(_, t), rest) => Cons(subst_type(s, t), subst_params(s, rest))
      })

    def ctor_sort(cs: List[Constructor], c: Id): Option[Id] =
      ((lookup_ctor(cs, c)) match {
        case Ok(Constructor(_, s, _)) => Some(s)
        case _ => None()
      })

    def field_types(cs: List[Constructor], ss: List[Sort], s: Id, tps: List[Type], c: Id): Option[List[Type]] =
      ((lookup_ctor(cs, c)) match {
        case Ok(Constructor(_, s2, fields)) => ((lookup_sort(ss, s)) match {
            case Ok(Sort(_, tparams, _, _)) => (if ((s2 == s)) {
                Some(subst_types(zip_params(tparams, tps), param_types(fields)))
              } else {
                None()
              })
            case _ => None()
          })
        case _ => None()
      })

    def field_type(sel: Id, fs: List[Param]): Option[Type] =
      ((fs) match {
        case Nil() => None()
        case Cons(Param(f, t), rest) => (if ((f == sel)) {
            Some(t)
          } else {
            field_type(sel, rest)
          })
      })

    def selector_types(cs: List[Constructor], s: Id, sub: List[Param], sel: Id): List[Type] =
      ((cs) match {
        case Nil() => Nil()
        case Cons(Constructor(_, s2, fs), rest) => (if ((s2 == s)) {
            ((field_type(sel, fs)) match {
              case Some(t) => Cons(erase(subst_type(sub, t)), selector_types(rest, s, sub, sel))
              case None() => selector_types(rest, s, sub, sel)
            })
          } else {
            selector_types(rest, s, sub, sel)
          })
      })

    def all_same_type(t: Type, ts: List[Type]): Boolean =
      ((ts) match {
        case Nil() => true
        case Cons(u, rest) => ((u == t) && all_same_type(t, rest))
      })

    def selector_type(cs: List[Constructor], ss: List[Sort], s: Id, tps: List[Type], sel: Id): Option[Type] =
      ((lookup_sort(ss, s)) match {
        case Ok(Sort(_, tparams, _, _)) => ((selector_types(cs, s, zip_params(tparams, tps), sel)) match {
            case Cons(t, rest) => (if (all_same_type(t, rest)) {
                Some(t)
              } else {
                None()
              })
            case Nil() => None()
          })
        case _ => None()
      })

    def sort_has_equality(ss: List[Sort], s: Id): Boolean =
      ((lookup_sort(ss, s)) match {
        case Ok(Sort(_, _, _, eq)) => ((eq) match {
            case Some(_) => true
            case None() => false
          })
        case _ => false
      })

    def ids_fit(xs: List[Id], ts: List[Type]): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(_, rest) => ((ts) match {
            case Nil() => false
            case Cons(_, more) => ids_fit(rest, more)
          })
      })

    def sort_arity_fits(ss: List[Sort], s: Id, tps: List[Type]): Boolean =
      ((lookup_sort(ss, s)) match {
        case Ok(Sort(_, tparams, _, _)) => ids_fit(tparams, tps)
        case _ => false
      })

    def eq_type(ss: List[Sort], es: List[Id], vs: List[Id], t: Type): Boolean =
      ((t) match {
        case IntegerType() => true
        case BooleanType() => true
        case UnitType() => true
        case CharType() => true
        case RealType() => true
        case StringType() => true
        case BVType(_, _) => true
        case FPType(_, _) => true
        case RoundingModeType() => true
        case TypeParameter(x) => mem_id(x, vs)
        case TupleType(ts) => eq_types(ss, es, vs, ts)
        case SetType(u) => eq_type(ss, es, vs, u)
        case BagType(u) => eq_type(ss, es, vs, u)
        case MapType(u, w) => (eq_type(ss, es, vs, u) && eq_type(ss, es, vs, w))
        case ADTType(s, tps) => (sort_has_equality(ss, s) || ((mem_id(s, es) && sort_arity_fits(ss, s, tps)) && eq_types(ss, es, vs, tps)))
        case _ => false
      })

    def eq_types(ss: List[Sort], es: List[Id], vs: List[Id], ts: List[Type]): Boolean =
      ((ts) match {
        case Nil() => true
        case Cons(t, rest) => (eq_type(ss, es, vs, t) && eq_types(ss, es, vs, rest))
      })

    def all_eq_types(ss: List[Sort], es: List[Id], vs: List[Id], ts: List[Type]): Boolean =
      eq_types(ss, es, vs, ts)

    def ctors_fields_eq(cs: List[Constructor], ss: List[Sort], es: List[Id], s: Id, tparams: List[Id]): Boolean =
      ((cs) match {
        case Nil() => true
        case Cons(Constructor(_, s2, fs), rest) => ((!((s2 == s)) || all_eq_types(ss, es, tparams, param_types(fs))) && ctors_fields_eq(rest, ss, es, s, tparams))
      })

    def sort_fields_eq(cs: List[Constructor], ss: List[Sort], es: List[Id], s: Id): Boolean =
      ((lookup_sort(ss, s)) match {
        case Ok(Sort(_, tparams, _, _)) => ctors_fields_eq(cs, ss, es, s, tparams)
        case _ => false
      })

    def filter_fields_eq(cs: List[Constructor], ss: List[Sort], es: List[Id], xs: List[Id]): List[Id] =
      ((xs) match {
        case Nil() => Nil()
        case Cons(x, rest) => (if (sort_fields_eq(cs, ss, es, x)) {
            Cons(x, filter_fields_eq(cs, ss, es, rest))
          } else {
            filter_fields_eq(cs, ss, es, rest)
          })
      })

    def all_fields_eq(cs: List[Constructor], ss: List[Sort], es: List[Id], xs: List[Id]): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(x, rest) => (sort_fields_eq(cs, ss, es, x) && all_fields_eq(cs, ss, es, rest))
      })

    def eq_sorts_iter(cs: List[Constructor], ss: List[Sort], k: BigInt, es: List[Id]): List[Id] =
      (if ((k <= BigInt(0))) {
        es
      } else {
        eq_sorts_iter(cs, ss, (k - BigInt(1)), filter_fields_eq(cs, ss, es, es))
      })

    def sort_ids(ss: List[Sort]): List[Id] =
      ((ss) match {
        case Nil() => Nil()
        case Cons(Sort(s, _, _, _), rest) => Cons(s, sort_ids(rest))
      })

    def sort_count(ss: List[Sort]): BigInt =
      ((ss) match {
        case Nil() => BigInt(0)
        case Cons(_, rest) => (BigInt(1) + sort_count(rest))
      })

    def eq_sorts(cs: List[Constructor], ss: List[Sort]): List[Id] =
      {
        val es = eq_sorts_iter(cs, ss, (sort_count(ss) + BigInt(1)), sort_ids(ss))
        (if (all_fields_eq(cs, ss, es, es)) {
          es
        } else {
          Nil()
        })
      }

    def find_instance(gt: List[Instance], g: Id, tps: List[Type]): Option[Instance] =
      ((gt) match {
        case Nil() => None()
        case Cons(i, rest) => ((i) match {
            case Instance(h, us, _, _) => (if (((h == g) && (erase_all(us) == tps))) {
                Some(i)
              } else {
                find_instance(rest, g, tps)
              })
          })
      })

    def invariant_ok(ss: List[Sort], gt: List[Instance], s: Id, tps: List[Type]): Boolean =
      ((lookup_sort(ss, s)) match {
        case Ok(Sort(_, _, inv, _)) => ((inv) match {
            case None() => true
            case Some(f) => ((find_instance(gt, f, tps)) match {
                case Some(Instance(_, _, ts, r)) => ((erase(r) == BooleanType()) && (erase_all(ts) == Cons(ADTType(s, tps), Nil())))
                case None() => false
              })
          })
        case _ => false
      })

    def is_error(e: Expr): Boolean =
      ((e) match {
        case Error() => true
        case _ => false
      })

    /** `ctx-vars` in the semantics, which quantifies over values: an oracle gives it. */
    def ctx_vars(ctx: List[Param], e: Expr): Boolean

    /** `eq-vars` in the semantics, which quantifies over values: an oracle gives it. */
    def eq_vars(cs: List[Constructor], ss: List[Sort], ctx: List[Param], e: Expr): Boolean

    def all_boolean(ts: List[Type]): Boolean =
      ((ts) match {
        case Nil() => true
        case Cons(t, rest) => ((t == BooleanType()) && all_boolean(rest))
      })

    def map_tuple_type(a: Option[List[Type]]): Option[Type] =
      ((a) match {
        case Some(ts) => Some(TupleType(ts))
        case None() => None()
      })

    def type_at(ts: List[Type], i: BigInt): Option[Type] =
      ((ts) match {
        case Nil() => None()
        case Cons(t, rest) => (if ((i == BigInt(1))) {
            Some(t)
          } else {
            type_at(rest, (i - BigInt(1)))
          })
      })

    def boolean_of(a: Option[Type]): Option[Type] =
      ((a) match {
        case Some(_) => Some(BooleanType())
        case None() => None()
      })

    def type_of(v_P: Program, gt: List[Instance], sub: List[Param], ctx: List[Param], e: Expr): Option[Type] =
      ((v_P) match {
        case Program(_, cs, ss, _, _, _) => ((e) match {
            case IntegerLiteral(_) => Some(IntegerType())
            case BooleanLiteral(_) => Some(BooleanType())
            case UnitLiteral() => Some(UnitType())
            case Variable(x) => erase_type(ctx_type(ctx, x))
            case Let(y, v, b) => ((type_of(v_P, gt, sub, ctx, v)) match {
                case Some(t) => type_of(v_P, gt, sub, Cons(Param(y, t), ctx), b)
                case None() => None()
              })
            case IfExpr(c, t, f) => (if (is_type(BooleanType(), type_of(v_P, gt, sub, ctx, c))) {
                (if (is_error(t)) {
                  type_of(v_P, gt, sub, ctx, f)
                } else {
                  (if (is_error(f)) {
                    type_of(v_P, gt, sub, ctx, t)
                  } else {
                    ((type_of(v_P, gt, sub, ctx, t)) match {
                      case Some(a) => ((type_of(v_P, gt, sub, ctx, f)) match {
                          case Some(b) => (if ((a == b)) {
                              Some(a)
                            } else {
                              None()
                            })
                          case None() => None()
                        })
                      case None() => None()
                    })
                  })
                })
              } else {
                None()
              })
            case Assume(p, b) => (if (is_type(BooleanType(), type_of(v_P, gt, sub, ctx, p))) {
                type_of(v_P, gt, sub, ctx, b)
              } else {
                None()
              })
            case And(es) => ((type_of_list(v_P, gt, sub, ctx, es)) match {
                case Some(ts) => (if (all_boolean(ts)) {
                    Some(BooleanType())
                  } else {
                    None()
                  })
                case None() => None()
              })
            case Or(es) => ((type_of_list(v_P, gt, sub, ctx, es)) match {
                case Some(ts) => (if (all_boolean(ts)) {
                    Some(BooleanType())
                  } else {
                    None()
                  })
                case None() => None()
              })
            case ADTSelector(a, sel) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(ADTType(s, tps)) => selector_type(cs, ss, s, tps, sel)
                case _ => None()
              })
            case CharLiteral(_) => Some(CharType())
            case BVLiteral(sg, w, _) => Some(BVType(sg, w))
            case FractionLiteral(_, _) => Some(RealType())
            case FPLiteral(ex, m, _) => Some(FPType(ex, m))
            case StringLiteral(_) => Some(StringType())
            case RoundNearestTiesToEven() => Some(RoundingModeType())
            case RoundNearestTiesToAway() => Some(RoundingModeType())
            case RoundTowardPositive() => Some(RoundingModeType())
            case RoundTowardNegative() => Some(RoundingModeType())
            case RoundTowardZero() => Some(RoundingModeType())
            case Plus(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case Minus(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case Times(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case Division(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case Remainder(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case Modulo(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVAnd(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVOr(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVXor(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVShiftLeft(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVAShiftRight(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BVLShiftRight(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case FPMax(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case FPMin(a, b) => scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case UMinus(a) => scalar_1(type_of(v_P, gt, sub, ctx, a))
            case BVNot(a) => scalar_1(type_of(v_P, gt, sub, ctx, a))
            case FPUMinus(a) => scalar_1(type_of(v_P, gt, sub, ctx, a))
            case FPAbs(a) => scalar_1(type_of(v_P, gt, sub, ctx, a))
            case LessThan(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case LessEquals(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case GreaterThan(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case GreaterEquals(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPEquals(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPLessThan(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPGreaterThan(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPLessEquals(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPGreaterEquals(a, b) => boolean_of(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b)))
            case FPIsZero(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsInfinite(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsNaN(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsNegative(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsPositive(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsNormal(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case FPIsSubnormal(a) => boolean_of(scalar_1(type_of(v_P, gt, sub, ctx, a)))
            case BVNarrowingCast(a, w) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BVType(sg, _)) => Some(BVType(sg, w))
                case _ => None()
              })
            case BVWideningCast(a, w) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BVType(sg, _)) => Some(BVType(sg, w))
                case _ => None()
              })
            case BVUnsignedToSigned(a) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BVType(_, w)) => Some(BVType(true, w))
                case _ => None()
              })
            case BVSignedToUnsigned(a) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BVType(_, w)) => Some(BVType(false, w))
                case _ => None()
              })
            case BVToInt(a) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BVType(_, _)) => Some(IntegerType())
                case _ => None()
              })
            case IntToBV(w, sg, a) => (if (is_type(IntegerType(), type_of(v_P, gt, sub, ctx, a))) {
                Some(BVType(sg, w))
              } else {
                None()
              })
            case StringConcat(a, b) => (if ((is_type(StringType(), type_of(v_P, gt, sub, ctx, a)) && is_type(StringType(), type_of(v_P, gt, sub, ctx, b)))) {
                Some(StringType())
              } else {
                None()
              })
            case SubString(a, b, c) => (if (((is_type(StringType(), type_of(v_P, gt, sub, ctx, a)) && is_type(IntegerType(), type_of(v_P, gt, sub, ctx, b))) && is_type(IntegerType(), type_of(v_P, gt, sub, ctx, c)))) {
                Some(StringType())
              } else {
                None()
              })
            case StringLength(a) => (if (is_type(StringType(), type_of(v_P, gt, sub, ctx, a))) {
                Some(IntegerType())
              } else {
                None()
              })
            case FPAdd(r, a, b) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
              } else {
                None()
              })
            case FPSub(r, a, b) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
              } else {
                None()
              })
            case FPMul(r, a, b) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
              } else {
                None()
              })
            case FPDiv(r, a, b) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
              } else {
                None()
              })
            case FPFMA(r, a, b, c) => (if ((is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r)) && is_some_type(scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, c))))) {
                scalar_2(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
              } else {
                None()
              })
            case FPRound(r, a) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_1(type_of(v_P, gt, sub, ctx, a))
              } else {
                None()
              })
            case Sqrt(r, a) => (if (is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r))) {
                scalar_1(type_of(v_P, gt, sub, ctx, a))
              } else {
                None()
              })
            case FPCast(ex, m, r, a) => (if ((is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r)) && is_some_type(scalar_1(type_of(v_P, gt, sub, ctx, a))))) {
                Some(FPType(ex, m))
              } else {
                None()
              })
            case FPFromBinary(ex, m, a) => (if (is_some_type(scalar_1(type_of(v_P, gt, sub, ctx, a)))) {
                Some(FPType(ex, m))
              } else {
                None()
              })
            case FPToBV(w, sg, r, a) => (if ((is_type(RoundingModeType(), type_of(v_P, gt, sub, ctx, r)) && is_some_type(scalar_1(type_of(v_P, gt, sub, ctx, a))))) {
                Some(BVType(sg, w))
              } else {
                None()
              })
            case FPToReal(a) => (if (is_some_type(scalar_1(type_of(v_P, gt, sub, ctx, a)))) {
                Some(RealType())
              } else {
                None()
              })
            case Implies(a, b) => (if ((is_type(BooleanType(), type_of(v_P, gt, sub, ctx, a)) && is_type(BooleanType(), type_of(v_P, gt, sub, ctx, b)))) {
                Some(BooleanType())
              } else {
                None()
              })
            case Equals(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(t) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(u) => (if ((u == t)) {
                        Some(BooleanType())
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case None() => None()
              })
            case Not(a) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BooleanType()) => Some(BooleanType())
                case _ => None()
              })
            case Tuple(es) => map_tuple_type(type_of_list(v_P, gt, sub, ctx, es))
            case TupleSelect(t, i) => ((type_of(v_P, gt, sub, ctx, t)) match {
                case Some(TupleType(ts)) => (if ((BigInt(1) <= i)) {
                    type_at(ts, i)
                  } else {
                    None()
                  })
                case _ => None()
              })
            case ADT(c, tps, args) => {
                val tps2 = erase_all(subst_types(sub, tps))
                ((ctor_sort(cs, c)) match {
                  case Some(s) => ((field_types(cs, ss, s, tps2, c)) match {
                      case Some(fs) => ((type_of_list(v_P, gt, sub, ctx, args)) match {
                          case Some(ats) => (if (((invariant_ok(ss, gt, s, tps2) && (ats == erase_all(fs))) && (!(sort_has_equality(ss, s)) || eq_types(ss, eq_sorts(cs, ss), Nil(), fs)))) {
                              Some(ADTType(s, tps2))
                            } else {
                              None()
                            })
                          case None() => None()
                        })
                      case None() => None()
                    })
                  case None() => None()
                })
              }
            case IsConstructor(a, _) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(ADTType(_, _)) => Some(BooleanType())
                case _ => None()
              })
            case Lambda(ps, b) => {
                val ts = subst_types(sub, param_types(ps))
                ((type_of(v_P, gt, sub, append_params(zip_params(param_ids(ps), erase_all(ts)), ctx), b)) match {
                  case Some(u) => Some(FunctionType(erase_all(ts), u))
                  case None() => None()
                })
              }
            case Application(f, args) => ((type_of(v_P, gt, sub, ctx, f)) match {
                case Some(FunctionType(ts, u)) => ((type_of_list(v_P, gt, sub, ctx, args)) match {
                    case Some(ats) => (if ((ats == ts)) {
                        Some(u)
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case _ => None()
              })
            case FunctionInvocation(g, tps, args) => ((find_instance(gt, g, erase_all(subst_types(sub, tps)))) match {
                case Some(Instance(_, _, ts, u)) => ((type_of_list(v_P, gt, sub, ctx, args)) match {
                    case Some(ats) => (if ((ats == erase_all(ts))) {
                        Some(erase(u))
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case None() => None()
              })
            case FiniteSet(es, base) => {
                val t = erase(subst_type(sub, base))
                ((type_of_list(v_P, gt, sub, ctx, es)) match {
                  case Some(ats) => (if (all_same_type(t, ats)) {
                      Some(SetType(t))
                    } else {
                      None()
                    })
                  case None() => None()
                })
              }
            case SetAdd(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(SetType(t)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(u) => (if ((u == t)) {
                        Some(SetType(t))
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case _ => None()
              })
            case ElementOfSet(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(u) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(SetType(t)) => (if ((u == t)) {
                        Some(BooleanType())
                      } else {
                        None()
                      })
                    case _ => None()
                  })
                case None() => None()
              })
            case SubsetOf(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(SetType(t)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(SetType(u)) => (if ((u == t)) {
                        Some(BooleanType())
                      } else {
                        None()
                      })
                    case _ => None()
                  })
                case _ => None()
              })
            case SetIntersection(a, b) => set_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case SetUnion(a, b) => set_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case SetDifference(a, b) => set_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case FiniteBag(es, base) => {
                val t = erase(subst_type(sub, base))
                (if (type_of_pairs(v_P, gt, sub, ctx, t, IntegerType(), es)) {
                  Some(BagType(t))
                } else {
                  None()
                })
              }
            case BagAdd(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(BagType(t)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(u) => (if ((u == t)) {
                        Some(BagType(t))
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case _ => None()
              })
            case MultiplicityInBag(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(u) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(BagType(t)) => (if ((u == t)) {
                        Some(IntegerType())
                      } else {
                        None()
                      })
                    case _ => None()
                  })
                case None() => None()
              })
            case BagIntersection(a, b) => bag_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BagUnion(a, b) => bag_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case BagDifference(a, b) => bag_op_type(type_of(v_P, gt, sub, ctx, a), type_of(v_P, gt, sub, ctx, b))
            case FiniteMap(es, d, kt, vt) => {
                val k = erase(subst_type(sub, kt))
                val v = erase(subst_type(sub, vt))
                ((type_of(v_P, gt, sub, ctx, d)) match {
                  case Some(v2) => (if ((type_of_pairs(v_P, gt, sub, ctx, k, v, es) && (v2 == v))) {
                      Some(MapType(k, v))
                    } else {
                      None()
                    })
                  case None() => None()
                })
              }
            case MapApply(a, b) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(MapType(k, v)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(k2) => (if ((k2 == k)) {
                        Some(v)
                      } else {
                        None()
                      })
                    case None() => None()
                  })
                case _ => None()
              })
            case MapUpdated(a, b, c) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(MapType(k, v)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(k2) => ((type_of(v_P, gt, sub, ctx, c)) match {
                        case Some(v2) => (if (((k2 == k) && (v2 == v))) {
                            Some(MapType(k, v))
                          } else {
                            None()
                          })
                        case None() => None()
                      })
                    case None() => None()
                  })
                case _ => None()
              })
            case MapMerge(a, b, c) => ((type_of(v_P, gt, sub, ctx, a)) match {
                case Some(SetType(k0)) => ((type_of(v_P, gt, sub, ctx, b)) match {
                    case Some(MapType(k, v)) => ((type_of(v_P, gt, sub, ctx, c)) match {
                        case Some(MapType(k2, v2)) => (if ((((k0 == k) && (k2 == k)) && (v2 == v))) {
                            Some(MapType(k, v))
                          } else {
                            None()
                          })
                        case _ => None()
                      })
                    case _ => None()
                  })
                case _ => None()
              })
            case PropAnd(_) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropOr(_) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropImplies(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropNot(_) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropEquals(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropIf(_, _, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case Forall(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case ExtEquals(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case ExtElementOfSet(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case ExtSubsetOf(_, _) => (if (ctx_vars(ctx, e)) {
                Some(PropType())
              } else {
                None()
              })
            case PropAssume(p, b) => (if (eq_vars(cs, ss, ctx, p)) {
                type_of(v_P, gt, sub, ctx, b)
              } else {
                None()
              })
            case _ => None()
          })
      })

    def set_op_type(a: Option[Type], b: Option[Type]): Option[Type] =
      ((a) match {
        case Some(SetType(t)) => ((b) match {
            case Some(SetType(u)) => (if ((u == t)) {
                Some(SetType(t))
              } else {
                None()
              })
            case _ => None()
          })
        case _ => None()
      })

    def bag_op_type(a: Option[Type], b: Option[Type]): Option[Type] =
      ((a) match {
        case Some(BagType(t)) => ((b) match {
            case Some(BagType(u)) => (if ((u == t)) {
                Some(BagType(t))
              } else {
                None()
              })
            case _ => None()
          })
        case _ => None()
      })

    def type_of_list(v_P: Program, gt: List[Instance], sub: List[Param], ctx: List[Param], es: List[Expr]): Option[List[Type]] =
      ((es) match {
        case Nil() => Some(Nil())
        case Cons(e, rest) => ((type_of(v_P, gt, sub, ctx, e)) match {
            case Some(t) => ((type_of_list(v_P, gt, sub, ctx, rest)) match {
                case Some(ts) => Some(Cons(t, ts))
                case None() => None()
              })
            case None() => None()
          })
      })

    def type_of_pairs(v_P: Program, gt: List[Instance], sub: List[Param], ctx: List[Param], k: Type, v: Type, es: List[ExprPair]): Boolean =
      ((es) match {
        case Nil() => true
        case Cons(ExprPair(a, b), rest) => ((is_type(k, type_of(v_P, gt, sub, ctx, a)) && is_type(v, type_of(v_P, gt, sub, ctx, b))) && type_of_pairs(v_P, gt, sub, ctx, k, v, rest))
      })

    def instances_ok(v_P: Program, gt: List[Instance], insts: List[Instance]): Boolean =
      ((insts) match {
        case Nil() => true
        case Cons(Instance(g, tps, ts, u), rest) => (((v_P) match {
            case Program(fs, _, _, _, _, _) => ((lookup_fun(fs, g)) match {
                case Ok(FunDef(_, tparams, ids, pts, r, body)) => {
                    val sub = zip_params(tparams, tps)
                    ((ids_fit_exactly(ids, ts) && ((erase_all(ts) == erase_all(subst_types(sub, pts))) && (erase(u) == erase(subst_type(sub, r))))) && is_type(erase(u), type_of(v_P, gt, sub, zip_params(ids, ts), body)))
                  }
                case _ => false
              })
          }) && instances_ok(v_P, gt, rest))
      })

    def ids_fit_exactly(xs: List[Id], ts: List[Type]): Boolean =
      ((xs) match {
        case Nil() => ((ts) match {
            case Nil() => true
            case _ => false
          })
        case Cons(_, rest) => ((ts) match {
            case Nil() => false
            case Cons(_, more) => ids_fit_exactly(rest, more)
          })
      })

    def env_subst(tys: List[TypeBinding]): List[Param] =
      ((tys) match {
        case Nil() => Nil()
        case Cons(TypeBinding(x, u, uenv), rest) => Cons(Param(x, resolve(uenv, u)), env_subst(rest))
      })

    def value_type(v_P: Program, gt: List[Instance], v: Value): Option[Type] = v match {
      case IntV(_) =>
        Some(IntegerType())
      case BoolV(_) =>
        Some(BooleanType())
      case UnitV() =>
        Some(UnitType())
      case CharV(_) =>
        Some(CharType())
      case RealV(_, _) =>
        Some(RealType())
      case StringV(_) =>
        Some(StringType())
      case BVV(sg, w, _) =>
        Some(BVType(sg, w))
      case FPV(ex, m, _) =>
        Some(FPType(ex, m))
      case RoundingModeV(_) =>
        Some(RoundingModeType())
      case TupleV(xs) =>
        map_tuple_type(value_types(v_P, gt, xs))
      case ClosureV(ps, b, env) =>
        ((env) match {
          case Env(tys, vars) => {
              val sub = env_subst(tys)
              {
                val ts = subst_types(sub, param_types(ps))
                ((captured_ctx(v_P, gt, Lambda(ps, b), Nil(), vars)) match {
                  case Some(ctx) => ((type_of(v_P, gt, sub, append_params(zip_params(param_ids(ps), erase_all(ts)), ctx), b)) match {
                      case Some(u) => Some(FunctionType(erase_all(ts), u))
                      case None() => None()
                    })
                  case None() => None()
                })
              }
            }
        })
      case SetV(t, _) =>
        Some(SetType(erase(t)))
      case BagV(t, _) =>
        Some(BagType(erase(t)))
      case MapV(k, t, _, _) =>
        Some(MapType(erase(k), erase(t)))
      case ADTV(c, tps, _) =>
        ((v_P) match {
          case Program(_, cs, _, _, _, _) => ((ctor_sort(cs, c)) match {
              case Some(s) => Some(ADTType(s, tps))
              case None() => None()
            })
        })
      case PropV(_, _) =>
        Some(PropType())
      case ArrayV(_) =>
        None()
    }

    def value_types(v_P: Program, gt: List[Instance], vs: List[Value]): Option[List[Type]] =
      ((vs) match {
        case Nil() => Some(Nil())
        case Cons(v, rest) => ((value_type(v_P, gt, v)) match {
            case Some(t) => ((value_types(v_P, gt, rest)) match {
                case Some(ts) => Some(Cons(t, ts))
                case None() => None()
              })
            case None() => None()
          })
      })

    def captured_ctx(v_P: Program, gt: List[Instance], e: Expr, seen: List[Id], bs: List[Binding]): Option[List[Param]] =
      ((bs) match {
        case Nil() => Some(Nil())
        case Cons(Binding(x, v), rest) => (if ((occurs_free(x, e) && !(mem_id(x, seen)))) {
            ((value_type(v_P, gt, v)) match {
              case Some(t) => ((captured_ctx(v_P, gt, e, Cons(x, seen), rest)) match {
                  case Some(ctx) => Some(Cons(Param(x, t), ctx))
                  case None() => None()
                })
              case None() => None()
            })
          } else {
            captured_ctx(v_P, gt, e, Cons(x, seen), rest)
          })
      })

    def base_value(t: Type, v: Value): Boolean =
      ((t) match {
        case IntegerType() => ((v) match {
            case IntV(_) => true
            case _ => false
          })
        case BooleanType() => ((v) match {
            case BoolV(_) => true
            case _ => false
          })
        case UnitType() => ((v) match {
            case UnitV() => true
            case _ => false
          })
        case CharType() => ((v) match {
            case CharV(_) => true
            case _ => false
          })
        case RealType() => ((v) match {
            case RealV(_, _) => true
            case _ => false
          })
        case StringType() => ((v) match {
            case StringV(_) => true
            case _ => false
          })
        case RoundingModeType() => ((v) match {
            case RoundingModeV(_) => true
            case _ => false
          })
        case TypeParameter(_) => ((v) match {
            case IntV(_) => true
            case _ => false
          })
        case BVType(sg, w) => ((v) match {
            case BVV(sg2, w2, _) => ((sg == sg2) && (w == w2))
            case _ => false
          })
        case FPType(ex, m) => ((v) match {
            case FPV(ex2, m2, _) => ((ex == ex2) && (m == m2))
            case _ => false
          })
        case _ => false
      })

    def value_checks(v_P: Program, gt: List[Instance], t: Type, v: Value): Boolean =
      ((t) match {
        case TupleType(ts) => ((v) match {
            case TupleV(xs) => values_check(v_P, gt, ts, xs)
            case _ => false
          })
        case ADTType(s, tps) => ((v) match {
            case ADTV(c, _, xs) => ((v_P) match {
                case Program(_, cs, ss, _, _, _) => ((field_types(cs, ss, s, tps, c)) match {
                    case Some(fs) => values_check(v_P, gt, erase_all(fs), xs)
                    case None() => false
                  })
              })
            case _ => false
          })
        case PropType() => ((v) match {
            case PropV(e, Env(_, vars)) => ((captured_ctx(v_P, gt, e, Nil(), vars)) match {
                case Some(ctx) => (ctx_vars(ctx, e) && captured_check(v_P, gt, e, Nil(), vars))
                case None() => false
              })
            case _ => false
          })
        case SetType(u) => ((v) match {
            case SetV(_, xs) => all_check(v_P, gt, u, xs)
            case _ => false
          })
        case BagType(u) => ((v) match {
            case BagV(_, xs) => bag_check(v_P, gt, u, xs)
            case _ => false
          })
        case MapType(k, w) => ((v) match {
            case MapV(_, _, xs, d) => (map_check(v_P, gt, k, w, xs) && value_checks(v_P, gt, w, d))
            case _ => false
          })
        case RefinementType(_, u, _) => value_checks(v_P, gt, u, v)
        case FunctionType(ts, u) => ((v) match {
            case ClosureV(ps, b, Env(tys, vars)) => ((value_type(v_P, gt, v)) match {
                case Some(ft) => ((erase(ft) == erase(t)) && captured_check(v_P, gt, Lambda(ps, b), Nil(), vars))
                case None() => false
              })
            case _ => false
          })
        case _ => base_value(t, v)
      })

    def values_check(v_P: Program, gt: List[Instance], ts: List[Type], vs: List[Value]): Boolean =
      ((ts) match {
        case Nil() => ((vs) match {
            case Nil() => true
            case _ => false
          })
        case Cons(t, rest) => ((vs) match {
            case Nil() => false
            case Cons(v, more) => (value_checks(v_P, gt, t, v) && values_check(v_P, gt, rest, more))
          })
      })

    def all_check(v_P: Program, gt: List[Instance], t: Type, vs: List[Value]): Boolean =
      ((vs) match {
        case Nil() => true
        case Cons(v, rest) => (value_checks(v_P, gt, t, v) && all_check(v_P, gt, t, rest))
      })

    def bag_check(v_P: Program, gt: List[Instance], t: Type, xs: List[BagEntry]): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(BagEntry(v, _), rest) => (value_checks(v_P, gt, t, v) && bag_check(v_P, gt, t, rest))
      })

    def map_check(v_P: Program, gt: List[Instance], k: Type, w: Type, xs: List[MapEntry]): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(MapEntry(a, b), rest) => ((value_checks(v_P, gt, k, a) && value_checks(v_P, gt, w, b)) && map_check(v_P, gt, k, w, rest))
      })

    def captured_check(v_P: Program, gt: List[Instance], e: Expr, seen: List[Id], bs: List[Binding]): Boolean =
      ((bs) match {
        case Nil() => true
        case Cons(Binding(x, v), rest) => (if ((occurs_free(x, e) && !(mem_id(x, seen)))) {
            (((value_type(v_P, gt, v)) match {
              case Some(t) => value_checks(v_P, gt, erase(t), v)
              case None() => false
            }) && captured_check(v_P, gt, e, Cons(x, seen), rest))
          } else {
            captured_check(v_P, gt, e, Cons(x, seen), rest)
          })
      })

    /** `admissible` in the semantics, which quantifies over values: an oracle gives it. */
    def admissible(v_P: Program, t: Type, v: Value): Boolean

    /** `assumption-holds` in the semantics, which quantifies over values: an oracle gives it. */
    def assumption_holds(v_P: Program, env: Env, prop: Expr): Boolean

    /** `assumption-fails` in the semantics, which quantifies over values: an oracle gives it. */
    def assumption_fails(v_P: Program, env: Env, prop: Expr): Boolean

    def equiv_chain(v: Value, vs: List[Value], w: Value): Boolean =
      ((vs) match {
        case Nil() => (equiv_value(v, w) || equiv_value(w, v))
        case Cons(u, rest) => ((equiv_value(v, u) || equiv_value(u, v)) && equiv_chain(u, rest, w))
      })

    def value_holds(v_P: Program, v: Value): Boolean =
      ((v) match {
        case BoolV(b) => b
        case PropV(t, env) => prop_holds(v_P, env, t)
        case _ => false
      })

    def value_fails(v_P: Program, v: Value): Boolean =
      ((v) match {
        case BoolV(b) => !(b)
        case PropV(t, env) => prop_fails(v_P, env, t)
        case _ => false
      })

    /** `prop-holds` in the semantics, which quantifies over values: an oracle gives it. */
    def prop_holds(v_P: Program, env: Env, t: Expr): Boolean

    /** `prop-fails` in the semantics, which quantifies over values: an oracle gives it. */
    def prop_fails(v_P: Program, env: Env, t: Expr): Boolean

    /** `fails` in the semantics, which quantifies over values: an oracle gives it. */
    def fails(v_P: Program, env: Env, prop: Expr): Boolean

    def all_hold(v_P: Program, env: Env, es: List[Expr]): Boolean =
      ((es) match {
        case Nil() => true
        case Cons(e, rest) => (holds(v_P, env, e) && all_hold(v_P, env, rest))
      })

    def some_holds(v_P: Program, env: Env, es: List[Expr]): Boolean =
      ((es) match {
        case Nil() => false
        case Cons(e, rest) => (holds(v_P, env, e) || (fails(v_P, env, e) && some_holds(v_P, env, rest)))
      })

    def some_fails(v_P: Program, env: Env, es: List[Expr]): Boolean =
      ((es) match {
        case Nil() => false
        case Cons(e, rest) => (fails(v_P, env, e) || (holds(v_P, env, e) && some_fails(v_P, env, rest)))
      })

    def all_fail(v_P: Program, env: Env, es: List[Expr]): Boolean =
      ((es) match {
        case Nil() => true
        case Cons(e, rest) => (fails(v_P, env, e) && all_fail(v_P, env, rest))
      })

    /** `ext-equal` in the semantics, which quantifies over values: an oracle gives it. */
    def ext_equal(v_P: Program, a: Value, b: Value): Boolean

    def all_ext_equal(v_P: Program, xs: List[Value], ys: List[Value]): Boolean =
      ((xs) match {
        case Nil() => ((ys) match {
            case Nil() => true
            case _ => false
          })
        case Cons(x, rest) => ((ys) match {
            case Nil() => false
            case Cons(y, more) => (ext_equal(v_P, x, y) && all_ext_equal(v_P, rest, more))
          })
      })

    def ext_member(v_P: Program, xs: List[Value], v: Value): Boolean =
      ((xs) match {
        case Nil() => false
        case Cons(x, rest) => (ext_equal(v_P, v, x) || ext_member(v_P, rest, v))
      })

    def ext_subset(v_P: Program, xs: List[Value], ys: List[Value]): Boolean =
      ((xs) match {
        case Nil() => true
        case Cons(x, rest) => (ext_member(v_P, ys, x) && ext_subset(v_P, rest, ys))
      })

    def mem_id(x: Id, xs: List[Id]): Boolean =
      ((xs) match {
        case Nil() => false
        case Cons(y, rest) => ((x == y) || mem_id(x, rest))
      })

    def capture(env: Env, e: Expr): Env =
      ((env) match {
        case Env(tys, vars) => Env(tys, sort_bindings(trim_vars(e, Nil(), vars)))
      })

    def sort_bindings(bs: List[Binding]): List[Binding] =
      ((bs) match {
        case Nil() => Nil()
        case Cons(b, rest) => insert_binding(b, sort_bindings(rest))
      })

    def insert_binding(b: Binding, bs: List[Binding]): List[Binding] =
      ((bs) match {
        case Nil() => Cons(b, Nil())
        case Cons(c, rest) => ((b) match {
            case Binding(x, _) => ((c) match {
                case Binding(y, _) => (if ((x < y)) {
                    Cons(b, bs)
                  } else {
                    Cons(c, insert_binding(b, rest))
                  })
              })
          })
      })

    def trim_vars(e: Expr, seen: List[Id], vars: List[Binding]): List[Binding] =
      ((vars) match {
        case Nil() => Nil()
        case Cons(Binding(y, v), rest) => (if ((occurs_free(y, e) && !(mem_id(y, seen)))) {
            Cons(Binding(y, v), trim_vars(e, Cons(y, seen), rest))
          } else {
            trim_vars(e, Cons(y, seen), rest)
          })
      })

    def occurs_free(x: Id, e: Expr): Boolean = e match {
      case Assume(pred1, body1) =>
        (occurs_free(x, pred1) || occurs_free(x, body1))
      case Variable(id1) =>
        (x == id1)
      case Let(id1, value1, body1) =>
        (occurs_free(x, value1) || (!((x == id1)) && occurs_free(x, body1)))
      case Application(callee1, args1) =>
        (occurs_free(x, callee1) || occurs_free_exprs(x, args1))
      case Lambda(params1, body1) =>
        (occurs_free_params(x, params1) || (!(mem_id(x, param_ids(params1))) && occurs_free(x, body1)))
      case Forall(params1, body1) =>
        (occurs_free_params(x, params1) || (!(mem_id(x, param_ids(params1))) && occurs_free(x, body1)))
      case UninterpretedCall(id1, tps1, args1) =>
        (occurs_free_types(x, tps1) || occurs_free_exprs(x, args1))
      case Error() =>
        false
      case FunctionInvocation(id1, tps1, args1) =>
        (occurs_free_types(x, tps1) || occurs_free_exprs(x, args1))
      case IfExpr(cond1, thenn1, elze1) =>
        (occurs_free(x, cond1) || (occurs_free(x, thenn1) || occurs_free(x, elze1)))
      case CharLiteral(code1) =>
        false
      case BVLiteral(signed1, width1, bits1) =>
        false
      case IntegerLiteral(value1) =>
        false
      case FractionLiteral(num1, den1) =>
        false
      case FPLiteral(exponent1, significand1, bits1) =>
        false
      case BooleanLiteral(value1) =>
        false
      case StringLiteral(chars1) =>
        false
      case UnitLiteral() =>
        false
      case RoundNearestTiesToEven() =>
        false
      case RoundNearestTiesToAway() =>
        false
      case RoundTowardPositive() =>
        false
      case RoundTowardNegative() =>
        false
      case RoundTowardZero() =>
        false
      case ADT(id1, tps1, args1) =>
        (occurs_free_types(x, tps1) || occurs_free_exprs(x, args1))
      case IsConstructor(expr1, id1) =>
        occurs_free(x, expr1)
      case ADTSelector(adt1, selector1) =>
        occurs_free(x, adt1)
      case Equals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case And(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case Or(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case Implies(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case Not(expr1) =>
        occurs_free(x, expr1)
      case StringConcat(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case SubString(expr1, start1, end1) =>
        (occurs_free(x, expr1) || (occurs_free(x, start1) || occurs_free(x, end1)))
      case StringLength(expr1) =>
        occurs_free(x, expr1)
      case Plus(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case Minus(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case UMinus(expr1) =>
        occurs_free(x, expr1)
      case Times(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case Division(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case Remainder(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case Modulo(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case LessThan(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case GreaterThan(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case LessEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case GreaterEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVNot(expr1) =>
        occurs_free(x, expr1)
      case BVAnd(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVOr(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVXor(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVShiftLeft(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVAShiftRight(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVLShiftRight(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BVNarrowingCast(expr1, width1) =>
        occurs_free(x, expr1)
      case BVWideningCast(expr1, width1) =>
        occurs_free(x, expr1)
      case BVUnsignedToSigned(expr1) =>
        occurs_free(x, expr1)
      case BVSignedToUnsigned(expr1) =>
        occurs_free(x, expr1)
      case BVToInt(expr1) =>
        occurs_free(x, expr1)
      case IntToBV(width1, signed1, expr1) =>
        occurs_free(x, expr1)
      case FPEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPAdd(rm1, lhs1, rhs1) =>
        (occurs_free(x, rm1) || (occurs_free(x, lhs1) || occurs_free(x, rhs1)))
      case FPSub(rm1, lhs1, rhs1) =>
        (occurs_free(x, rm1) || (occurs_free(x, lhs1) || occurs_free(x, rhs1)))
      case FPUMinus(expr1) =>
        occurs_free(x, expr1)
      case FPFMA(rm1, e11, e21, e31) =>
        (occurs_free(x, rm1) || (occurs_free(x, e11) || (occurs_free(x, e21) || occurs_free(x, e31))))
      case FPMul(rm1, lhs1, rhs1) =>
        (occurs_free(x, rm1) || (occurs_free(x, lhs1) || occurs_free(x, rhs1)))
      case FPDiv(rm1, lhs1, rhs1) =>
        (occurs_free(x, rm1) || (occurs_free(x, lhs1) || occurs_free(x, rhs1)))
      case FPAbs(expr1) =>
        occurs_free(x, expr1)
      case FPMax(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPMin(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPRound(rm1, expr1) =>
        (occurs_free(x, rm1) || occurs_free(x, expr1))
      case Sqrt(rm1, expr1) =>
        (occurs_free(x, rm1) || occurs_free(x, expr1))
      case FPCast(exponent1, significand1, rm1, expr1) =>
        (occurs_free(x, rm1) || occurs_free(x, expr1))
      case FPFromBinary(exponent1, significand1, expr1) =>
        occurs_free(x, expr1)
      case FPToBV(width1, signed1, rm1, expr1) =>
        (occurs_free(x, rm1) || occurs_free(x, expr1))
      case FPToReal(expr1) =>
        occurs_free(x, expr1)
      case FPLessThan(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPGreaterThan(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPLessEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPGreaterEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FPIsZero(expr1) =>
        occurs_free(x, expr1)
      case FPIsInfinite(expr1) =>
        occurs_free(x, expr1)
      case FPIsNaN(expr1) =>
        occurs_free(x, expr1)
      case FPIsNegative(expr1) =>
        occurs_free(x, expr1)
      case FPIsPositive(expr1) =>
        occurs_free(x, expr1)
      case FPIsNormal(expr1) =>
        occurs_free(x, expr1)
      case FPIsSubnormal(expr1) =>
        occurs_free(x, expr1)
      case Tuple(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case TupleSelect(tuple1, index1) =>
        occurs_free(x, tuple1)
      case FiniteSet(elems1, base1) =>
        (occurs_free_exprs(x, elems1) || occurs_free_type(x, base1))
      case SetAdd(set1, elem1) =>
        (occurs_free(x, set1) || occurs_free(x, elem1))
      case ElementOfSet(elem1, set1) =>
        (occurs_free(x, elem1) || occurs_free(x, set1))
      case SubsetOf(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case SetIntersection(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case SetUnion(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case SetDifference(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FiniteBag(elems1, base1) =>
        (occurs_free_entries(x, elems1) || occurs_free_type(x, base1))
      case BagAdd(bag1, elem1) =>
        (occurs_free(x, bag1) || occurs_free(x, elem1))
      case MultiplicityInBag(elem1, bag1) =>
        (occurs_free(x, elem1) || occurs_free(x, bag1))
      case BagIntersection(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BagUnion(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case BagDifference(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FiniteMap(pairs1, default1, keys1, values1) =>
        (occurs_free_entries(x, pairs1) || (occurs_free(x, default1) || (occurs_free_type(x, keys1) || occurs_free_type(x, values1))))
      case MapApply(map1, key1) =>
        (occurs_free(x, map1) || occurs_free(x, key1))
      case MapUpdated(map1, key1, value1) =>
        (occurs_free(x, map1) || (occurs_free(x, key1) || occurs_free(x, value1)))
      case MapMerge(mask1, map11, map21) =>
        (occurs_free(x, mask1) || (occurs_free(x, map11) || occurs_free(x, map21)))
      case PropAnd(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case PropOr(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case PropImplies(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case PropNot(expr1) =>
        occurs_free(x, expr1)
      case PropEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case PropIf(cond1, thenn1, elze1) =>
        (occurs_free(x, cond1) || (occurs_free(x, thenn1) || occurs_free(x, elze1)))
      case PropAssume(pred1, body1) =>
        (occurs_free(x, pred1) || occurs_free(x, body1))
      case ExtEquals(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case ExtElementOfSet(elem1, set1) =>
        (occurs_free(x, elem1) || occurs_free(x, set1))
      case ExtSubsetOf(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case NoTree() =>
        false
      case Choose(res1, tps1, args1, tpe1, pred1) =>
        (occurs_free_types(x, tps1) || (occurs_free_exprs(x, args1) || (occurs_free_type(x, tpe1) || (!((x == res1)) && occurs_free(x, pred1)))))
      case Require(pred1, body1) =>
        (occurs_free(x, pred1) || occurs_free(x, body1))
      case Annotated(body1) =>
        occurs_free(x, body1)
      case Ensuring(body1, res1, post1) =>
        (occurs_free(x, body1) || (!((x == res1)) && occurs_free(x, post1)))
      case Assert(pred1, body1) =>
        (occurs_free(x, pred1) || occurs_free(x, body1))
      case MatchExpr(scrutinee1, cases1) =>
        (occurs_free(x, scrutinee1) || occurs_free_cases(x, cases1))
      case Passes(in1, out1, cases1) =>
        (occurs_free(x, in1) || (occurs_free(x, out1) || occurs_free_cases(x, cases1)))
      case JVMDivision(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case JVMRemainder(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case JVMShiftLeft(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case JVMAShiftRight(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case JVMLShiftRight(lhs1, rhs1) =>
        (occurs_free(x, lhs1) || occurs_free(x, rhs1))
      case FiniteArray(elems1) =>
        occurs_free_exprs(x, elems1)
      case LargeArray(elems1, default1, size1) =>
        (occurs_free_array_entries(x, elems1) || (occurs_free(x, default1) || occurs_free(x, size1)))
      case ArraySelect(array1, index1) =>
        (occurs_free(x, array1) || occurs_free(x, index1))
      case ArrayUpdated(array1, index1, value1) =>
        (occurs_free(x, array1) || (occurs_free(x, index1) || occurs_free(x, value1)))
      case ArrayLength(array1) =>
        occurs_free(x, array1)
      case Decreases(body1) =>
        occurs_free(x, body1)
      case Max(exprs1) =>
        occurs_free_exprs(x, exprs1)
      case SizedADT(id1, tps1, args1, size1) =>
        (occurs_free_types(x, tps1) || (occurs_free_exprs(x, args1) || occurs_free(x, size1)))
    }

    def occurs_free_exprs(x: Id, es: List[Expr]): Boolean =
      ((es) match {
        case Nil() => false
        case Cons(e, rest) => (occurs_free(x, e) || occurs_free_exprs(x, rest))
      })

    def occurs_free_entries(x: Id, es: List[ExprPair]): Boolean =
      ((es) match {
        case Nil() => false
        case Cons(ExprPair(a, b), rest) => ((occurs_free(x, a) || occurs_free(x, b)) || occurs_free_entries(x, rest))
      })

    def occurs_free_type(x: Id, t: Type): Boolean = t match {
      case IntegerType() =>
        false
      case BooleanType() =>
        false
      case UnitType() =>
        false
      case CharType() =>
        false
      case RealType() =>
        false
      case StringType() =>
        false
      case BVType(signed1, width1) =>
        false
      case FPType(exponent1, significand1) =>
        false
      case RoundingModeType() =>
        false
      case TypeParameter(id1) =>
        false
      case TupleType(elems1) =>
        occurs_free_types(x, elems1)
      case SetType(elem1) =>
        occurs_free_type(x, elem1)
      case BagType(elem1) =>
        occurs_free_type(x, elem1)
      case MapType(from1, to1) =>
        (occurs_free_type(x, from1) || occurs_free_type(x, to1))
      case FunctionType(from1, to1) =>
        (occurs_free_types(x, from1) || occurs_free_type(x, to1))
      case ADTType(sort1, args1) =>
        occurs_free_types(x, args1)
      case RefinementType(id1, base1, prop1) =>
        (occurs_free_type(x, base1) || (!((x == id1)) && occurs_free(x, prop1)))
      case PropType() =>
        false
      case PiType(params1, to1) =>
        (occurs_free_params(x, params1) || (!(mem_id(x, param_ids(params1))) && occurs_free_type(x, to1)))
      case SigmaType(params1, to1) =>
        (occurs_free_params(x, params1) || (!(mem_id(x, param_ids(params1))) && occurs_free_type(x, to1)))
      case ArrayType(base1) =>
        occurs_free_type(x, base1)
    }

    def occurs_free_types(x: Id, ts: List[Type]): Boolean =
      ((ts) match {
        case Nil() => false
        case Cons(t, rest) => (occurs_free_type(x, t) || occurs_free_types(x, rest))
      })

    def occurs_free_params(x: Id, ps: List[Param]): Boolean =
      ((ps) match {
        case Nil() => false
        case Cons(Param(y, t), rest) => (occurs_free_type(x, t) || (!((x == y)) && occurs_free_params(x, rest)))
      })

    def append_pairs(xs: List[IdPair], ys: List[IdPair]): List[IdPair] =
      ((xs) match {
        case Nil() => ys
        case Cons(x, rest) => Cons(x, append_pairs(rest, ys))
      })

    def join_pairs(a: Option[List[IdPair]], b: Option[List[IdPair]]): Option[List[IdPair]] =
      ((a) match {
        case None() => None()
        case Some(xs) => ((b) match {
            case None() => None()
            case Some(ys) => Some(append_pairs(xs, ys))
          })
      })

    def pairs_if(c: Boolean): Option[List[IdPair]] =
      (if (c) {
        Some(Nil())
      } else {
        None()
      })

    def pair_var(rho: List[IdPair], x: Id, y: Id): Option[List[IdPair]] =
      ((rho) match {
        case Nil() => Some(Cons(IdPair(x, y), Nil()))
        case Cons(IdPair(a, b), rest) => (if ((x == a)) {
            pairs_if((y == b))
          } else {
            (if ((y == b)) {
              None()
            } else {
              pair_var(rest, x, y)
            })
          })
      })

    def bind_pairs(ps: List[Param], qs: List[Param], rho: List[IdPair]): List[IdPair] =
      ((ps) match {
        case Nil() => rho
        case Cons(Param(x, _), ps2) => ((qs) match {
            case Nil() => rho
            case Cons(Param(y, _), qs2) => Cons(IdPair(x, y), bind_pairs(ps2, qs2, rho))
          })
      })

    def bind_pairs_seq(ps: List[Param], qs: List[Param], rho: List[IdPair]): List[IdPair] =
      ((ps) match {
        case Nil() => rho
        case Cons(Param(x, _), ps2) => ((qs) match {
            case Nil() => rho
            case Cons(Param(y, _), qs2) => bind_pairs_seq(ps2, qs2, Cons(IdPair(x, y), rho))
          })
      })

    def forget_pairs(p: Option[List[IdPair]]): Option[List[IdPair]] =
      ((p) match {
        case None() => None()
        case Some(_) => Some(Nil())
      })

    def bound(tys: List[TypeBinding], t: Type): Boolean =
      ((t) match {
        case TypeParameter(x) => ((lookup_type(tys, x)) match {
            case None() => false
            case _ => true
          })
        case _ => false
      })

    def closed_pairs(p: Option[List[IdPair]]): Option[List[IdPair]] =
      ((p) match {
        case Some(Nil()) => Some(Nil())
        case _ => None()
      })

    def pair_expr(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], e: Expr, f: Expr): Option[List[IdPair]] = e match {
      case Assume(pred1, body1) =>
        ((f) match {
          case Assume(pred2, body2) => join_pairs(pair_expr(tys1, tys2, rho, pred1, pred2), pair_expr(tys1, tys2, rho, body1, body2))
          case _ => None()
        })
      case Variable(id1) =>
        ((f) match {
          case Variable(id2) => pair_var(rho, id1, id2)
          case _ => None()
        })
      case Let(id1, value1, body1) =>
        ((f) match {
          case Let(id2, value2, body2) => join_pairs(pair_expr(tys1, tys2, rho, value1, value2), pair_expr(tys1, tys2, Cons(IdPair(id1, id2), rho), body1, body2))
          case _ => None()
        })
      case Application(callee1, args1) =>
        ((f) match {
          case Application(callee2, args2) => join_pairs(pair_expr(tys1, tys2, rho, callee1, callee2), pair_exprs(tys1, tys2, rho, args1, args2))
          case _ => None()
        })
      case Lambda(params1, body1) =>
        ((f) match {
          case Lambda(params2, body2) => join_pairs(pair_params(tys1, tys2, rho, params1, params2), pair_expr(tys1, tys2, bind_pairs(params1, params2, rho), body1, body2))
          case _ => None()
        })
      case Forall(params1, body1) =>
        ((f) match {
          case Forall(params2, body2) => join_pairs(pair_params(tys1, tys2, rho, params1, params2), pair_expr(tys1, tys2, bind_pairs(params1, params2, rho), body1, body2))
          case _ => None()
        })
      case UninterpretedCall(id1, tps1, args1) =>
        ((f) match {
          case UninterpretedCall(id2, tps2, args2) => join_pairs(pairs_if((id1 == id2)), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), pair_exprs(tys1, tys2, rho, args1, args2)))
          case _ => None()
        })
      case Error() =>
        ((f) match {
          case Error() => Some(Nil())
          case _ => None()
        })
      case FunctionInvocation(id1, tps1, args1) =>
        ((f) match {
          case FunctionInvocation(id2, tps2, args2) => join_pairs(pairs_if((id1 == id2)), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), pair_exprs(tys1, tys2, rho, args1, args2)))
          case _ => None()
        })
      case IfExpr(cond1, thenn1, elze1) =>
        ((f) match {
          case IfExpr(cond2, thenn2, elze2) => join_pairs(pair_expr(tys1, tys2, rho, cond1, cond2), join_pairs(pair_expr(tys1, tys2, rho, thenn1, thenn2), pair_expr(tys1, tys2, rho, elze1, elze2)))
          case _ => None()
        })
      case CharLiteral(code1) =>
        ((f) match {
          case CharLiteral(code2) => pairs_if((code1 == code2))
          case _ => None()
        })
      case BVLiteral(signed1, width1, bits1) =>
        ((f) match {
          case BVLiteral(signed2, width2, bits2) => join_pairs(pairs_if((signed1 == signed2)), join_pairs(pairs_if((width1 == width2)), pairs_if((bits1 == bits2))))
          case _ => None()
        })
      case IntegerLiteral(value1) =>
        ((f) match {
          case IntegerLiteral(value2) => pairs_if((value1 == value2))
          case _ => None()
        })
      case FractionLiteral(num1, den1) =>
        ((f) match {
          case FractionLiteral(num2, den2) => join_pairs(pairs_if((num1 == num2)), pairs_if((den1 == den2)))
          case _ => None()
        })
      case FPLiteral(exponent1, significand1, bits1) =>
        ((f) match {
          case FPLiteral(exponent2, significand2, bits2) => join_pairs(pairs_if((exponent1 == exponent2)), join_pairs(pairs_if((significand1 == significand2)), pairs_if((bits1 == bits2))))
          case _ => None()
        })
      case BooleanLiteral(value1) =>
        ((f) match {
          case BooleanLiteral(value2) => pairs_if((value1 == value2))
          case _ => None()
        })
      case StringLiteral(chars1) =>
        ((f) match {
          case StringLiteral(chars2) => pairs_if((chars1 == chars2))
          case _ => None()
        })
      case UnitLiteral() =>
        ((f) match {
          case UnitLiteral() => Some(Nil())
          case _ => None()
        })
      case RoundNearestTiesToEven() =>
        ((f) match {
          case RoundNearestTiesToEven() => Some(Nil())
          case _ => None()
        })
      case RoundNearestTiesToAway() =>
        ((f) match {
          case RoundNearestTiesToAway() => Some(Nil())
          case _ => None()
        })
      case RoundTowardPositive() =>
        ((f) match {
          case RoundTowardPositive() => Some(Nil())
          case _ => None()
        })
      case RoundTowardNegative() =>
        ((f) match {
          case RoundTowardNegative() => Some(Nil())
          case _ => None()
        })
      case RoundTowardZero() =>
        ((f) match {
          case RoundTowardZero() => Some(Nil())
          case _ => None()
        })
      case ADT(id1, tps1, args1) =>
        ((f) match {
          case ADT(id2, tps2, args2) => join_pairs(pairs_if((id1 == id2)), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), pair_exprs(tys1, tys2, rho, args1, args2)))
          case _ => None()
        })
      case IsConstructor(expr1, id1) =>
        ((f) match {
          case IsConstructor(expr2, id2) => join_pairs(pair_expr(tys1, tys2, rho, expr1, expr2), pairs_if((id1 == id2)))
          case _ => None()
        })
      case ADTSelector(adt1, selector1) =>
        ((f) match {
          case ADTSelector(adt2, selector2) => join_pairs(pair_expr(tys1, tys2, rho, adt1, adt2), pairs_if((selector1 == selector2)))
          case _ => None()
        })
      case Equals(lhs1, rhs1) =>
        ((f) match {
          case Equals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case And(exprs1) =>
        ((f) match {
          case And(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case Or(exprs1) =>
        ((f) match {
          case Or(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case Implies(lhs1, rhs1) =>
        ((f) match {
          case Implies(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case Not(expr1) =>
        ((f) match {
          case Not(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case StringConcat(lhs1, rhs1) =>
        ((f) match {
          case StringConcat(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case SubString(expr1, start1, end1) =>
        ((f) match {
          case SubString(expr2, start2, end2) => join_pairs(pair_expr(tys1, tys2, rho, expr1, expr2), join_pairs(pair_expr(tys1, tys2, rho, start1, start2), pair_expr(tys1, tys2, rho, end1, end2)))
          case _ => None()
        })
      case StringLength(expr1) =>
        ((f) match {
          case StringLength(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case Plus(lhs1, rhs1) =>
        ((f) match {
          case Plus(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case Minus(lhs1, rhs1) =>
        ((f) match {
          case Minus(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case UMinus(expr1) =>
        ((f) match {
          case UMinus(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case Times(lhs1, rhs1) =>
        ((f) match {
          case Times(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case Division(lhs1, rhs1) =>
        ((f) match {
          case Division(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case Remainder(lhs1, rhs1) =>
        ((f) match {
          case Remainder(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case Modulo(lhs1, rhs1) =>
        ((f) match {
          case Modulo(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case LessThan(lhs1, rhs1) =>
        ((f) match {
          case LessThan(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case GreaterThan(lhs1, rhs1) =>
        ((f) match {
          case GreaterThan(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case LessEquals(lhs1, rhs1) =>
        ((f) match {
          case LessEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case GreaterEquals(lhs1, rhs1) =>
        ((f) match {
          case GreaterEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVNot(expr1) =>
        ((f) match {
          case BVNot(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case BVAnd(lhs1, rhs1) =>
        ((f) match {
          case BVAnd(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVOr(lhs1, rhs1) =>
        ((f) match {
          case BVOr(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVXor(lhs1, rhs1) =>
        ((f) match {
          case BVXor(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVShiftLeft(lhs1, rhs1) =>
        ((f) match {
          case BVShiftLeft(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVAShiftRight(lhs1, rhs1) =>
        ((f) match {
          case BVAShiftRight(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVLShiftRight(lhs1, rhs1) =>
        ((f) match {
          case BVLShiftRight(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BVNarrowingCast(expr1, width1) =>
        ((f) match {
          case BVNarrowingCast(expr2, width2) => join_pairs(pair_expr(tys1, tys2, rho, expr1, expr2), pairs_if((width1 == width2)))
          case _ => None()
        })
      case BVWideningCast(expr1, width1) =>
        ((f) match {
          case BVWideningCast(expr2, width2) => join_pairs(pair_expr(tys1, tys2, rho, expr1, expr2), pairs_if((width1 == width2)))
          case _ => None()
        })
      case BVUnsignedToSigned(expr1) =>
        ((f) match {
          case BVUnsignedToSigned(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case BVSignedToUnsigned(expr1) =>
        ((f) match {
          case BVSignedToUnsigned(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case BVToInt(expr1) =>
        ((f) match {
          case BVToInt(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case IntToBV(width1, signed1, expr1) =>
        ((f) match {
          case IntToBV(width2, signed2, expr2) => join_pairs(pairs_if((width1 == width2)), join_pairs(pairs_if((signed1 == signed2)), pair_expr(tys1, tys2, rho, expr1, expr2)))
          case _ => None()
        })
      case FPEquals(lhs1, rhs1) =>
        ((f) match {
          case FPEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPAdd(rm1, lhs1, rhs1) =>
        ((f) match {
          case FPAdd(rm2, lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2)))
          case _ => None()
        })
      case FPSub(rm1, lhs1, rhs1) =>
        ((f) match {
          case FPSub(rm2, lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2)))
          case _ => None()
        })
      case FPUMinus(expr1) =>
        ((f) match {
          case FPUMinus(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPFMA(rm1, e11, e21, e31) =>
        ((f) match {
          case FPFMA(rm2, e12, e22, e32) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), join_pairs(pair_expr(tys1, tys2, rho, e11, e12), join_pairs(pair_expr(tys1, tys2, rho, e21, e22), pair_expr(tys1, tys2, rho, e31, e32))))
          case _ => None()
        })
      case FPMul(rm1, lhs1, rhs1) =>
        ((f) match {
          case FPMul(rm2, lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2)))
          case _ => None()
        })
      case FPDiv(rm1, lhs1, rhs1) =>
        ((f) match {
          case FPDiv(rm2, lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2)))
          case _ => None()
        })
      case FPAbs(expr1) =>
        ((f) match {
          case FPAbs(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPMax(lhs1, rhs1) =>
        ((f) match {
          case FPMax(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPMin(lhs1, rhs1) =>
        ((f) match {
          case FPMin(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPRound(rm1, expr1) =>
        ((f) match {
          case FPRound(rm2, expr2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), pair_expr(tys1, tys2, rho, expr1, expr2))
          case _ => None()
        })
      case Sqrt(rm1, expr1) =>
        ((f) match {
          case Sqrt(rm2, expr2) => join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), pair_expr(tys1, tys2, rho, expr1, expr2))
          case _ => None()
        })
      case FPCast(exponent1, significand1, rm1, expr1) =>
        ((f) match {
          case FPCast(exponent2, significand2, rm2, expr2) => join_pairs(pairs_if((exponent1 == exponent2)), join_pairs(pairs_if((significand1 == significand2)), join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), pair_expr(tys1, tys2, rho, expr1, expr2))))
          case _ => None()
        })
      case FPFromBinary(exponent1, significand1, expr1) =>
        ((f) match {
          case FPFromBinary(exponent2, significand2, expr2) => join_pairs(pairs_if((exponent1 == exponent2)), join_pairs(pairs_if((significand1 == significand2)), pair_expr(tys1, tys2, rho, expr1, expr2)))
          case _ => None()
        })
      case FPToBV(width1, signed1, rm1, expr1) =>
        ((f) match {
          case FPToBV(width2, signed2, rm2, expr2) => join_pairs(pairs_if((width1 == width2)), join_pairs(pairs_if((signed1 == signed2)), join_pairs(pair_expr(tys1, tys2, rho, rm1, rm2), pair_expr(tys1, tys2, rho, expr1, expr2))))
          case _ => None()
        })
      case FPToReal(expr1) =>
        ((f) match {
          case FPToReal(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPLessThan(lhs1, rhs1) =>
        ((f) match {
          case FPLessThan(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPGreaterThan(lhs1, rhs1) =>
        ((f) match {
          case FPGreaterThan(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPLessEquals(lhs1, rhs1) =>
        ((f) match {
          case FPLessEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPGreaterEquals(lhs1, rhs1) =>
        ((f) match {
          case FPGreaterEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FPIsZero(expr1) =>
        ((f) match {
          case FPIsZero(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsInfinite(expr1) =>
        ((f) match {
          case FPIsInfinite(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsNaN(expr1) =>
        ((f) match {
          case FPIsNaN(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsNegative(expr1) =>
        ((f) match {
          case FPIsNegative(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsPositive(expr1) =>
        ((f) match {
          case FPIsPositive(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsNormal(expr1) =>
        ((f) match {
          case FPIsNormal(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case FPIsSubnormal(expr1) =>
        ((f) match {
          case FPIsSubnormal(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case Tuple(exprs1) =>
        ((f) match {
          case Tuple(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case TupleSelect(tuple1, index1) =>
        ((f) match {
          case TupleSelect(tuple2, index2) => join_pairs(pair_expr(tys1, tys2, rho, tuple1, tuple2), pairs_if((index1 == index2)))
          case _ => None()
        })
      case FiniteSet(elems1, base1) =>
        ((f) match {
          case FiniteSet(elems2, base2) => join_pairs(pair_exprs(tys1, tys2, rho, elems1, elems2), pair_type(tys1, tys2, rho, base1, base2))
          case _ => None()
        })
      case SetAdd(set1, elem1) =>
        ((f) match {
          case SetAdd(set2, elem2) => join_pairs(pair_expr(tys1, tys2, rho, set1, set2), pair_expr(tys1, tys2, rho, elem1, elem2))
          case _ => None()
        })
      case ElementOfSet(elem1, set1) =>
        ((f) match {
          case ElementOfSet(elem2, set2) => join_pairs(pair_expr(tys1, tys2, rho, elem1, elem2), pair_expr(tys1, tys2, rho, set1, set2))
          case _ => None()
        })
      case SubsetOf(lhs1, rhs1) =>
        ((f) match {
          case SubsetOf(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case SetIntersection(lhs1, rhs1) =>
        ((f) match {
          case SetIntersection(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case SetUnion(lhs1, rhs1) =>
        ((f) match {
          case SetUnion(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case SetDifference(lhs1, rhs1) =>
        ((f) match {
          case SetDifference(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FiniteBag(elems1, base1) =>
        ((f) match {
          case FiniteBag(elems2, base2) => join_pairs(pair_entries(tys1, tys2, rho, elems1, elems2), pair_type(tys1, tys2, rho, base1, base2))
          case _ => None()
        })
      case BagAdd(bag1, elem1) =>
        ((f) match {
          case BagAdd(bag2, elem2) => join_pairs(pair_expr(tys1, tys2, rho, bag1, bag2), pair_expr(tys1, tys2, rho, elem1, elem2))
          case _ => None()
        })
      case MultiplicityInBag(elem1, bag1) =>
        ((f) match {
          case MultiplicityInBag(elem2, bag2) => join_pairs(pair_expr(tys1, tys2, rho, elem1, elem2), pair_expr(tys1, tys2, rho, bag1, bag2))
          case _ => None()
        })
      case BagIntersection(lhs1, rhs1) =>
        ((f) match {
          case BagIntersection(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BagUnion(lhs1, rhs1) =>
        ((f) match {
          case BagUnion(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case BagDifference(lhs1, rhs1) =>
        ((f) match {
          case BagDifference(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FiniteMap(pairs1, default1, keys1, values1) =>
        ((f) match {
          case FiniteMap(pairs2, default2, keys2, values2) => join_pairs(pair_entries(tys1, tys2, rho, pairs1, pairs2), join_pairs(pair_expr(tys1, tys2, rho, default1, default2), join_pairs(pair_type(tys1, tys2, rho, keys1, keys2), pair_type(tys1, tys2, rho, values1, values2))))
          case _ => None()
        })
      case MapApply(map1, key1) =>
        ((f) match {
          case MapApply(map2, key2) => join_pairs(pair_expr(tys1, tys2, rho, map1, map2), pair_expr(tys1, tys2, rho, key1, key2))
          case _ => None()
        })
      case MapUpdated(map1, key1, value1) =>
        ((f) match {
          case MapUpdated(map2, key2, value2) => join_pairs(pair_expr(tys1, tys2, rho, map1, map2), join_pairs(pair_expr(tys1, tys2, rho, key1, key2), pair_expr(tys1, tys2, rho, value1, value2)))
          case _ => None()
        })
      case MapMerge(mask1, map11, map21) =>
        ((f) match {
          case MapMerge(mask2, map12, map22) => join_pairs(pair_expr(tys1, tys2, rho, mask1, mask2), join_pairs(pair_expr(tys1, tys2, rho, map11, map12), pair_expr(tys1, tys2, rho, map21, map22)))
          case _ => None()
        })
      case PropAnd(exprs1) =>
        ((f) match {
          case PropAnd(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case PropOr(exprs1) =>
        ((f) match {
          case PropOr(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case PropImplies(lhs1, rhs1) =>
        ((f) match {
          case PropImplies(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case PropNot(expr1) =>
        ((f) match {
          case PropNot(expr2) => pair_expr(tys1, tys2, rho, expr1, expr2)
          case _ => None()
        })
      case PropEquals(lhs1, rhs1) =>
        ((f) match {
          case PropEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case PropIf(cond1, thenn1, elze1) =>
        ((f) match {
          case PropIf(cond2, thenn2, elze2) => join_pairs(pair_expr(tys1, tys2, rho, cond1, cond2), join_pairs(pair_expr(tys1, tys2, rho, thenn1, thenn2), pair_expr(tys1, tys2, rho, elze1, elze2)))
          case _ => None()
        })
      case PropAssume(pred1, body1) =>
        ((f) match {
          case PropAssume(pred2, body2) => join_pairs(pair_expr(tys1, tys2, rho, pred1, pred2), pair_expr(tys1, tys2, rho, body1, body2))
          case _ => None()
        })
      case ExtEquals(lhs1, rhs1) =>
        ((f) match {
          case ExtEquals(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case ExtElementOfSet(elem1, set1) =>
        ((f) match {
          case ExtElementOfSet(elem2, set2) => join_pairs(pair_expr(tys1, tys2, rho, elem1, elem2), pair_expr(tys1, tys2, rho, set1, set2))
          case _ => None()
        })
      case ExtSubsetOf(lhs1, rhs1) =>
        ((f) match {
          case ExtSubsetOf(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case NoTree() =>
        ((f) match {
          case NoTree() => Some(Nil())
          case _ => None()
        })
      case Choose(res1, tps1, args1, tpe1, pred1) =>
        ((f) match {
          case Choose(res2, tps2, args2, tpe2, pred2) => join_pairs(pairs_if((res1 == res2)), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), join_pairs(pair_exprs(tys1, tys2, rho, args1, args2), join_pairs(pair_type(tys1, tys2, rho, tpe1, tpe2), pair_expr(tys1, tys2, Cons(IdPair(res1, res2), rho), pred1, pred2)))))
          case _ => None()
        })
      case Require(pred1, body1) =>
        ((f) match {
          case Require(pred2, body2) => join_pairs(pair_expr(tys1, tys2, rho, pred1, pred2), pair_expr(tys1, tys2, rho, body1, body2))
          case _ => None()
        })
      case Annotated(body1) =>
        ((f) match {
          case Annotated(body2) => pair_expr(tys1, tys2, rho, body1, body2)
          case _ => None()
        })
      case Ensuring(body1, res1, post1) =>
        ((f) match {
          case Ensuring(body2, res2, post2) => join_pairs(pair_expr(tys1, tys2, rho, body1, body2), pair_expr(tys1, tys2, Cons(IdPair(res1, res2), rho), post1, post2))
          case _ => None()
        })
      case Assert(pred1, body1) =>
        ((f) match {
          case Assert(pred2, body2) => join_pairs(pair_expr(tys1, tys2, rho, pred1, pred2), pair_expr(tys1, tys2, rho, body1, body2))
          case _ => None()
        })
      case MatchExpr(scrutinee1, cases1) =>
        ((f) match {
          case MatchExpr(scrutinee2, cases2) => join_pairs(pair_expr(tys1, tys2, rho, scrutinee1, scrutinee2), pair_cases(tys1, tys2, rho, cases1, cases2))
          case _ => None()
        })
      case Passes(in1, out1, cases1) =>
        ((f) match {
          case Passes(in2, out2, cases2) => join_pairs(pair_expr(tys1, tys2, rho, in1, in2), join_pairs(pair_expr(tys1, tys2, rho, out1, out2), pair_cases(tys1, tys2, rho, cases1, cases2)))
          case _ => None()
        })
      case JVMDivision(lhs1, rhs1) =>
        ((f) match {
          case JVMDivision(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case JVMRemainder(lhs1, rhs1) =>
        ((f) match {
          case JVMRemainder(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case JVMShiftLeft(lhs1, rhs1) =>
        ((f) match {
          case JVMShiftLeft(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case JVMAShiftRight(lhs1, rhs1) =>
        ((f) match {
          case JVMAShiftRight(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case JVMLShiftRight(lhs1, rhs1) =>
        ((f) match {
          case JVMLShiftRight(lhs2, rhs2) => join_pairs(pair_expr(tys1, tys2, rho, lhs1, lhs2), pair_expr(tys1, tys2, rho, rhs1, rhs2))
          case _ => None()
        })
      case FiniteArray(elems1) =>
        ((f) match {
          case FiniteArray(elems2) => pair_exprs(tys1, tys2, rho, elems1, elems2)
          case _ => None()
        })
      case LargeArray(elems1, default1, size1) =>
        ((f) match {
          case LargeArray(elems2, default2, size2) => join_pairs(pair_array_entries(tys1, tys2, rho, elems1, elems2), join_pairs(pair_expr(tys1, tys2, rho, default1, default2), pair_expr(tys1, tys2, rho, size1, size2)))
          case _ => None()
        })
      case ArraySelect(array1, index1) =>
        ((f) match {
          case ArraySelect(array2, index2) => join_pairs(pair_expr(tys1, tys2, rho, array1, array2), pair_expr(tys1, tys2, rho, index1, index2))
          case _ => None()
        })
      case ArrayUpdated(array1, index1, value1) =>
        ((f) match {
          case ArrayUpdated(array2, index2, value2) => join_pairs(pair_expr(tys1, tys2, rho, array1, array2), join_pairs(pair_expr(tys1, tys2, rho, index1, index2), pair_expr(tys1, tys2, rho, value1, value2)))
          case _ => None()
        })
      case ArrayLength(array1) =>
        ((f) match {
          case ArrayLength(array2) => pair_expr(tys1, tys2, rho, array1, array2)
          case _ => None()
        })
      case Decreases(body1) =>
        ((f) match {
          case Decreases(body2) => pair_expr(tys1, tys2, rho, body1, body2)
          case _ => None()
        })
      case Max(exprs1) =>
        ((f) match {
          case Max(exprs2) => pair_exprs(tys1, tys2, rho, exprs1, exprs2)
          case _ => None()
        })
      case SizedADT(id1, tps1, args1, size1) =>
        ((f) match {
          case SizedADT(id2, tps2, args2, size2) => join_pairs(pairs_if((id1 == id2)), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), join_pairs(pair_exprs(tys1, tys2, rho, args1, args2), pair_expr(tys1, tys2, rho, size1, size2))))
          case _ => None()
        })
    }

    def pair_type(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], t: Type, u: Type): Option[List[IdPair]] =
      (if (bound(tys1, t)) {
        (if (bound(tys2, u)) {
          pair_bound_left(tys1, tys2, t, u)
        } else {
          pair_unfold_left(tys1, tys2, t, u)
        })
      } else {
        (if (bound(tys2, u)) {
          pair_unfold_right(tys1, tys2, t, u)
        } else {
          pair_shape(tys1, tys2, rho, t, u)
        })
      })

    def pair_unfold_left(bs: List[TypeBinding], tys2: List[TypeBinding], t: Type, u: Type): Option[List[IdPair]] =
      ((bs) match {
        case Nil() => None()
        case Cons(TypeBinding(x, t1, tenv), rest) => (if ((TypeParameter(x) == t)) {
            closed_pairs(pair_type(tenv, tys2, Nil(), t1, u))
          } else {
            pair_unfold_left(rest, tys2, t, u)
          })
      })

    def pair_unfold_right(tys1: List[TypeBinding], bs: List[TypeBinding], t: Type, u: Type): Option[List[IdPair]] =
      ((bs) match {
        case Nil() => None()
        case Cons(TypeBinding(y, u1, uenv), rest) => (if ((TypeParameter(y) == u)) {
            closed_pairs(pair_type(tys1, uenv, Nil(), t, u1))
          } else {
            pair_unfold_right(tys1, rest, t, u)
          })
      })

    def pair_bound_left(bs: List[TypeBinding], tys2: List[TypeBinding], t: Type, u: Type): Option[List[IdPair]] =
      ((bs) match {
        case Nil() => None()
        case Cons(TypeBinding(x, t1, tenv), rest) => (if ((TypeParameter(x) == t)) {
            pair_bound_right(tenv, t1, tys2, u)
          } else {
            pair_bound_left(rest, tys2, t, u)
          })
      })

    def pair_bound_right(tenv: List[TypeBinding], t: Type, bs: List[TypeBinding], u: Type): Option[List[IdPair]] =
      ((bs) match {
        case Nil() => None()
        case Cons(TypeBinding(y, u1, uenv), rest) => (if ((TypeParameter(y) == u)) {
            forget_pairs(pair_type(tenv, uenv, Nil(), t, u1))
          } else {
            pair_bound_right(tenv, t, rest, u)
          })
      })

    def pair_shape(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], t: Type, u: Type): Option[List[IdPair]] = t match {
      case IntegerType() =>
        ((u) match {
          case IntegerType() => Some(Nil())
          case _ => None()
        })
      case BooleanType() =>
        ((u) match {
          case BooleanType() => Some(Nil())
          case _ => None()
        })
      case UnitType() =>
        ((u) match {
          case UnitType() => Some(Nil())
          case _ => None()
        })
      case CharType() =>
        ((u) match {
          case CharType() => Some(Nil())
          case _ => None()
        })
      case RealType() =>
        ((u) match {
          case RealType() => Some(Nil())
          case _ => None()
        })
      case StringType() =>
        ((u) match {
          case StringType() => Some(Nil())
          case _ => None()
        })
      case BVType(signed1, width1) =>
        ((u) match {
          case BVType(signed2, width2) => join_pairs(pairs_if((signed1 == signed2)), pairs_if((width1 == width2)))
          case _ => None()
        })
      case FPType(exponent1, significand1) =>
        ((u) match {
          case FPType(exponent2, significand2) => join_pairs(pairs_if((exponent1 == exponent2)), pairs_if((significand1 == significand2)))
          case _ => None()
        })
      case RoundingModeType() =>
        ((u) match {
          case RoundingModeType() => Some(Nil())
          case _ => None()
        })
      case TypeParameter(id1) =>
        ((u) match {
          case TypeParameter(id2) => pairs_if((id1 == id2))
          case _ => None()
        })
      case TupleType(elems1) =>
        ((u) match {
          case TupleType(elems2) => pair_types(tys1, tys2, rho, elems1, elems2)
          case _ => None()
        })
      case SetType(elem1) =>
        ((u) match {
          case SetType(elem2) => pair_type(tys1, tys2, rho, elem1, elem2)
          case _ => None()
        })
      case BagType(elem1) =>
        ((u) match {
          case BagType(elem2) => pair_type(tys1, tys2, rho, elem1, elem2)
          case _ => None()
        })
      case MapType(from1, to1) =>
        ((u) match {
          case MapType(from2, to2) => join_pairs(pair_type(tys1, tys2, rho, from1, from2), pair_type(tys1, tys2, rho, to1, to2))
          case _ => None()
        })
      case FunctionType(from1, to1) =>
        ((u) match {
          case FunctionType(from2, to2) => join_pairs(pair_types(tys1, tys2, rho, from1, from2), pair_type(tys1, tys2, rho, to1, to2))
          case _ => None()
        })
      case ADTType(sort1, args1) =>
        ((u) match {
          case ADTType(sort2, args2) => join_pairs(pairs_if((sort1 == sort2)), pair_types(tys1, tys2, rho, args1, args2))
          case _ => None()
        })
      case RefinementType(id1, base1, prop1) =>
        ((u) match {
          case RefinementType(id2, base2, prop2) => join_pairs(pair_type(tys1, tys2, rho, base1, base2), pair_expr(tys1, tys2, Cons(IdPair(id1, id2), rho), prop1, prop2))
          case _ => None()
        })
      case PropType() =>
        ((u) match {
          case PropType() => Some(Nil())
          case _ => None()
        })
      case PiType(params1, to1) =>
        ((u) match {
          case PiType(params2, to2) => join_pairs(pair_params(tys1, tys2, rho, params1, params2), pair_type(tys1, tys2, bind_pairs(params1, params2, rho), to1, to2))
          case _ => None()
        })
      case SigmaType(params1, to1) =>
        ((u) match {
          case SigmaType(params2, to2) => join_pairs(pair_params(tys1, tys2, rho, params1, params2), pair_type(tys1, tys2, bind_pairs_seq(params1, params2, rho), to1, to2))
          case _ => None()
        })
      case ArrayType(base1) =>
        ((u) match {
          case ArrayType(base2) => pair_type(tys1, tys2, rho, base1, base2)
          case _ => None()
        })
    }

    def pair_params(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], ps: List[Param], qs: List[Param]): Option[List[IdPair]] =
      ((ps) match {
        case Nil() => ((qs) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(Param(x, t), ps2) => ((qs) match {
            case Cons(Param(y, u), qs2) => join_pairs(pair_type(tys1, tys2, rho, t, u), pair_params(tys1, tys2, Cons(IdPair(x, y), rho), ps2, qs2))
            case _ => None()
          })
      })

    def pair_exprs(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], es: List[Expr], fs: List[Expr]): Option[List[IdPair]] =
      ((es) match {
        case Nil() => ((fs) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(e, es2) => ((fs) match {
            case Cons(f, fs2) => join_pairs(pair_expr(tys1, tys2, rho, e, f), pair_exprs(tys1, tys2, rho, es2, fs2))
            case _ => None()
          })
      })

    def pair_entries(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], es: List[ExprPair], fs: List[ExprPair]): Option[List[IdPair]] =
      ((es) match {
        case Nil() => ((fs) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(ExprPair(a, b), es2) => ((fs) match {
            case Cons(ExprPair(c, d), fs2) => join_pairs(join_pairs(pair_expr(tys1, tys2, rho, a, c), pair_expr(tys1, tys2, rho, b, d)), pair_entries(tys1, tys2, rho, es2, fs2))
            case _ => None()
          })
      })

    def pair_types(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], ts: List[Type], us: List[Type]): Option[List[IdPair]] =
      ((ts) match {
        case Nil() => ((us) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(t, ts2) => ((us) match {
            case Cons(u, us2) => join_pairs(pair_type(tys1, tys2, rho, t, u), pair_types(tys1, tys2, rho, ts2, us2))
            case _ => None()
          })
      })

    def equiv_value(v: Value, w: Value): Boolean = v match {
      case IntV(_) =>
        (v == w)
      case BoolV(_) =>
        (v == w)
      case UnitV() =>
        (v == w)
      case CharV(_) =>
        (v == w)
      case RealV(_, _) =>
        (v == w)
      case StringV(_) =>
        (v == w)
      case BVV(_, _, _) =>
        (v == w)
      case FPV(_, _, _) =>
        (v == w)
      case RoundingModeV(_) =>
        (v == w)
      case TupleV(vs) =>
        ((w) match {
          case TupleV(ws) => equiv_values(vs, ws)
          case _ => false
        })
      case ClosureV(ps, b, env) =>
        ((env) match {
          case Env(tys, vars) => ((w) match {
              case ClosureV(qs, c, Env(tys2, vars2)) => ((join_pairs(pair_params(tys, tys2, Nil(), ps, qs), pair_expr(tys, tys2, bind_pairs(ps, qs, Nil()), b, c))) match {
                  case Some(pairs) => equiv_captures(pairs, vars, vars2)
                  case None() => false
                })
              case _ => false
            })
        })
      case SetV(t, xs) =>
        ((w) match {
          case SetV(u, ys) => ((erase(t) == erase(u)) && equiv_values(xs, ys))
          case _ => false
        })
      case BagV(t, xs) =>
        ((w) match {
          case BagV(u, ys) => ((erase(t) == erase(u)) && equiv_bag(xs, ys))
          case _ => false
        })
      case MapV(k, t, xs, d) =>
        ((w) match {
          case MapV(k2, t2, ys, e) => (((erase(k) == erase(k2)) && (erase(t) == erase(t2))) && (equiv_map(xs, ys) && equiv_value(d, e)))
          case _ => false
        })
      case ADTV(c, tps, vs) =>
        ((w) match {
          case ADTV(c2, tps2, ws) => (((c == c2) && (tps == tps2)) && equiv_values(vs, ws))
          case _ => false
        })
      case PropV(t, env) =>
        ((env) match {
          case Env(tys, vars) => ((w) match {
              case PropV(u, Env(tys2, vars2)) => ((pair_expr(tys, tys2, Nil(), t, u)) match {
                  case Some(pairs) => equiv_captures(pairs, vars, vars2)
                  case None() => false
                })
              case _ => false
            })
        })
      case ArrayV(xs) =>
        ((w) match {
          case ArrayV(ys) => equiv_values(xs, ys)
          case _ => false
        })
    }

    def equiv_values(vs: List[Value], ws: List[Value]): Boolean =
      ((vs) match {
        case Nil() => ((ws) match {
            case Nil() => true
            case _ => false
          })
        case Cons(v, vs2) => ((ws) match {
            case Cons(w, ws2) => (equiv_value(v, w) && equiv_values(vs2, ws2))
            case _ => false
          })
      })

    def equiv_bag(xs: List[BagEntry], ys: List[BagEntry]): Boolean =
      ((xs) match {
        case Nil() => ((ys) match {
            case Nil() => true
            case _ => false
          })
        case Cons(BagEntry(v, n), xs2) => ((ys) match {
            case Cons(BagEntry(w, m), ys2) => (((n == m) && equiv_value(v, w)) && equiv_bag(xs2, ys2))
            case _ => false
          })
      })

    def equiv_map(xs: List[MapEntry], ys: List[MapEntry]): Boolean =
      ((xs) match {
        case Nil() => ((ys) match {
            case Nil() => true
            case _ => false
          })
        case Cons(MapEntry(k, v), xs2) => ((ys) match {
            case Cons(MapEntry(l, w), ys2) => ((equiv_value(k, l) && equiv_value(v, w)) && equiv_map(xs2, ys2))
            case _ => false
          })
      })

    def equiv_captures(pairs: List[IdPair], vars1: List[Binding], vars2: List[Binding]): Boolean =
      ((pairs) match {
        case Nil() => true
        case Cons(IdPair(x, y), rest) => (equiv_lookup(x, vars1, y, vars2) && equiv_captures(rest, vars1, vars2))
      })

    def equiv_lookup(x: Id, vars1: List[Binding], y: Id, vars2: List[Binding]): Boolean =
      ((vars1) match {
        case Nil() => unbound(y, vars2)
        case Cons(Binding(z, v), rest) => (if ((x == z)) {
            equiv_found(v, y, vars2)
          } else {
            equiv_lookup(x, rest, y, vars2)
          })
      })

    def equiv_found(v: Value, y: Id, vars2: List[Binding]): Boolean =
      ((vars2) match {
        case Nil() => false
        case Cons(Binding(z, w), rest) => (if ((y == z)) {
            equiv_value(v, w)
          } else {
            equiv_found(v, y, rest)
          })
      })

    def unbound(y: Id, vars: List[Binding]): Boolean =
      ((vars) match {
        case Nil() => true
        case Cons(Binding(z, _), rest) => (!((y == z)) && unbound(y, rest))
      })

    def equiv_result(r: Result[Value], s: Result[Value]): Boolean =
      ((r) match {
        case Ok(v) => ((s) match {
            case Ok(w) => equiv_value(v, w)
            case _ => false
          })
        case Stuck() => ((s) match {
            case Stuck() => true
            case _ => false
          })
        case OutOfFuel() => ((s) match {
            case OutOfFuel() => true
            case _ => false
          })
      })

    def respects_value_eq(v_P: Program, fuel: BigInt, a: Value, b: Value, a2: Value, b2: Value): Boolean =
      (!((equiv_value(a, a2) && equiv_value(b, b2))) || (value_eq(v_P, fuel, a, b) == value_eq(v_P, fuel, a2, b2)))

    def respects_set_contains(v_P: Program, fuel: BigInt, xs: List[Value], v: Value, ys: List[Value], w: Value): Boolean =
      (!((equiv_values(xs, ys) && equiv_value(v, w))) || (set_contains(v_P, fuel, xs, v) == set_contains(v_P, fuel, ys, w)))

    def respects_subset(v_P: Program, fuel: BigInt, xs: List[Value], ys: List[Value], xs2: List[Value], ys2: List[Value]): Boolean =
      (!((equiv_values(xs, xs2) && equiv_values(ys, ys2))) || (subset(v_P, fuel, xs, ys) == subset(v_P, fuel, xs2, ys2)))

    def respects_bag_get(v_P: Program, fuel: BigInt, xs: List[BagEntry], v: Value, ys: List[BagEntry], w: Value): Boolean =
      (!((equiv_bag(xs, ys) && equiv_value(v, w))) || (bag_get(v_P, fuel, xs, v) == bag_get(v_P, fuel, ys, w)))

    def respects_map_get(v_P: Program, fuel: BigInt, xs: List[MapEntry], k: Value, d: Value, ys: List[MapEntry], l: Value, e: Value): Boolean =
      (!((equiv_map(xs, ys) && (equiv_value(k, l) && equiv_value(d, e)))) || equiv_result(map_get(v_P, fuel, xs, k, d), map_get(v_P, fuel, ys, l, e)))

    def respects_resolve(tys1: List[TypeBinding], t: Type, tys2: List[TypeBinding], u: Type): Boolean =
      ((pair_type(tys1, tys2, Nil(), t, u)) match {
        case None() => true
        case Some(_) => (erase(resolve(tys1, t)) == erase(resolve(tys2, u)))
      })

    def respects_resolve_all(tys1: List[TypeBinding], ts: List[Type], tys2: List[TypeBinding], us: List[Type]): Boolean =
      ((pair_types(tys1, tys2, Nil(), ts, us)) match {
        case None() => true
        case Some(_) => (erase_all(resolve_all(tys1, ts)) == erase_all(resolve_all(tys2, us)))
      })

    def respects_assumption(v_P: Program, env: Env, p: Expr, env2: Env, q: Expr): Boolean =
      (!(equiv_value(PropV(p, env), PropV(q, env2))) || ((assumption_holds(v_P, env, p) == assumption_holds(v_P, env2, q)) && (assumption_fails(v_P, env, p) == assumption_fails(v_P, env2, q))))

    def respects_admits(v_P: Program, t: Type, v: Value, w: Value): Boolean =
      (!(equiv_value(v, w)) || (admits(v_P, t, v) == admits(v_P, t, w)))

    def admitted(v_P: Program, t: Type, v: Value): Boolean =
      (admissible(v_P, t, v) && ((v) match {
        case ClosureV(_, body, _) => (inert_expr(body) || admits(v_P, erase(t), v))
        case _ => false
      }))

    def inert_expr(e: Expr): Boolean =
      ((e) match {
        case IntegerLiteral(_) => true
        case BooleanLiteral(_) => true
        case UnitLiteral() => true
        case Error() => true
        case _ => false
      })

    def eval_cases(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, v: Value, cases: List[MatchCase], none: Result[Value]): Result[Value] =
      ((cases) match {
        case Nil() => none
        case Cons(MatchCase(pat, guard, rhs), rest) => match_pattern(v_P, guarded, fuel, env, v, pat) match {
            case Ok(m) => ((m) match {
              case None() => eval_cases(v_P, guarded, fuel, env, v, rest, none)
              case Some(bs) => ((env) match {
                  case Env(tys, vars) => {
                      val inner = Env(tys, append_env(bs, vars))
                      ((guard) match {
                        case None() => eval(v_P, guarded, fuel, inner, rhs)
                        case Some(g) => eval_bool(v_P, guarded, fuel, inner, g) match {
                            case Ok(b) => (if (b) {
                              eval(v_P, guarded, fuel, inner, rhs)
                            } else {
                              eval_cases(v_P, guarded, fuel, env, v, rest, none)
                            })
                            case Stuck() => Stuck()
                            case OutOfFuel() => OutOfFuel()
                          }
                      })
                    }
                })
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def bind_binder(b: Option[Id], v: Value, bs: List[Binding]): List[Binding] =
      ((b) match {
        case None() => bs
        case Some(x) => Cons(Binding(x, v), bs)
      })

    def add_binder(b: Option[Id], v: Value, m: Option[List[Binding]]): Option[List[Binding]] =
      ((m) match {
        case None() => None()
        case Some(bs) => Some(bind_binder(b, v, bs))
      })

    def match_pattern(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, v: Value, p: Pattern): Result[Option[List[Binding]]] =
      ((p) match {
        case WildcardPattern(b) => Ok(Some(bind_binder(b, v, Nil())))
        case ADTPattern(b, c, subs) => ((v) match {
            case ADTV(d, _, vs) => (if ((c == d)) {
                match_patterns(v_P, guarded, fuel, env, vs, subs) match {
                  case Ok(m) => Ok(add_binder(b, v, m))
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
              } else {
                Ok(None())
              })
            case _ => Stuck()
          })
        case TuplePattern(b, subs) => ((v) match {
            case TupleV(vs) => match_patterns(v_P, guarded, fuel, env, vs, subs) match {
                case Ok(m) => Ok(add_binder(b, v, m))
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
            case _ => Stuck()
          })
        case LiteralPattern(b, lit) => eval(v_P, guarded, fuel, env, lit) match {
            case Ok(l) => value_eq(v_P, fuel, v, l) match {
              case Ok(same) => (if (same) {
                Ok(Some(bind_binder(b, v, Nil())))
              } else {
                Ok(None())
              })
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
        case AlternativePattern(b, subs) => match_any(v_P, guarded, fuel, env, v, subs) match {
            case Ok(any) => (if (any) {
              Ok(Some(bind_binder(b, v, Nil())))
            } else {
              Ok(None())
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
        case RefinementPattern(under, x, pred) => match_pattern(v_P, guarded, fuel, env, v, under) match {
            case Ok(m) => ((m) match {
              case None() => Ok(None())
              case Some(bs) => eval_bool(v_P, guarded, fuel, env_bind(env, x, v), pred) match {
                  case Ok(b) => (if (b) {
                    Ok(Some(bs))
                  } else {
                    Ok(None())
                  })
                  case Stuck() => Stuck()
                  case OutOfFuel() => OutOfFuel()
                }
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
        case UnapplyPattern(b, recs, f, tps, is_empty, is_empty_tps, get, get_tps, subs) => eval_list(v_P, guarded, fuel, env, recs) match {
            case Ok(rs) => call(v_P, guarded, fuel, f, tps, env_types(env), append_values(rs, Cons(v, Nil()))) match {
              case Ok(u) => call(v_P, guarded, fuel, is_empty, is_empty_tps, env_types(env), Cons(u, Nil())) match {
                case Ok(e) => ((e) match {
                  case BoolV(true) => Ok(None())
                  case BoolV(false) => call(v_P, guarded, fuel, get, get_tps, env_types(env), Cons(u, Nil())) match {
                      case Ok(g) => match_patterns(v_P, guarded, fuel, env, unapplied(g, patterns_length(subs)), subs) match {
                        case Ok(m) => Ok(add_binder(b, v, m))
                        case Stuck() => Stuck()
                        case OutOfFuel() => OutOfFuel()
                      }
                      case Stuck() => Stuck()
                      case OutOfFuel() => OutOfFuel()
                    }
                  case _ => Stuck()
                })
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def unapplied(g: Value, n: BigInt): List[Value] =
      (if ((n == BigInt(1))) {
        Cons(g, Nil())
      } else {
        ((g) match {
          case TupleV(vs) => vs
          case _ => Nil()
        })
      })

    def patterns_length(ps: List[Pattern]): BigInt =
      ((ps) match {
        case Nil() => BigInt(0)
        case Cons(_, rest) => (BigInt(1) + patterns_length(rest))
      })

    def match_any(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, v: Value, ps: List[Pattern]): Result[Boolean] =
      ((ps) match {
        case Nil() => Ok(false)
        case Cons(p, rest) => match_pattern(v_P, guarded, fuel, env, v, p) match {
            case Ok(m) => ((m) match {
              case None() => match_any(v_P, guarded, fuel, env, v, rest)
              case Some(_) => Ok(true)
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def match_patterns(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, vs: List[Value], ps: List[Pattern]): Result[Option[List[Binding]]] =
      ((ps) match {
        case Nil() => ((vs) match {
            case Nil() => Ok(Some(Nil()))
            case _ => Stuck()
          })
        case Cons(p, rest) => ((vs) match {
            case Nil() => Stuck()
            case Cons(v, others) => match_pattern(v_P, guarded, fuel, env, v, p) match {
                case Ok(m) => ((m) match {
                  case None() => Ok(None())
                  case Some(bs) => match_patterns(v_P, guarded, fuel, env, others, rest) match {
                      case Ok(n) => ((n) match {
                        case None() => Ok(None())
                        case Some(cs) => Ok(Some(append_env(bs, cs)))
                      })
                      case Stuck() => Stuck()
                      case OutOfFuel() => OutOfFuel()
                    }
                })
                case Stuck() => Stuck()
                case OutOfFuel() => OutOfFuel()
              }
          })
      })

    def append_values(xs: List[Value], ys: List[Value]): List[Value] =
      ((xs) match {
        case Nil() => ys
        case Cons(x, rest) => Cons(x, append_values(rest, ys))
      })

    def zero_divisor(b: Value): Boolean =
      ((b) match {
        case IntV(y) => (y == BigInt(0))
        case BVV(_, _, y) => (y == BigInt(0))
        case _ => false
      })

    def jvm_shift(op: BitOp, a: Value, b: Value): Result[Value] =
      ((a) match {
        case BVV(s, w, x) => ((b) match {
            case BVV(t, v, y) => (if (same_bv(s, w, t, v)) {
                Ok(bit_op(op, s, w, x, emod(y, w)))
              } else {
                Stuck()
              })
            case _ => Stuck()
          })
        case _ => Stuck()
      })

    def eval_array(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[List[Value]] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(a) => ((a) match {
          case ArrayV(vs) => Ok(vs)
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def eval_index(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, e: Expr): Result[BigInt] =
      eval(v_P, guarded, fuel, env, e) match {
        case Ok(a) => ((a) match {
          case BVV(s, w, x) => Ok(bv_int(s, w, x))
          case _ => Stuck()
        })
        case Stuck() => Stuck()
        case OutOfFuel() => OutOfFuel()
      }

    def eval_entries(v_P: Program, guarded: Boolean, fuel: BigInt, env: Env, es: List[ArrayEntry]): Result[List[ArrayEntryValue]] =
      ((es) match {
        case Nil() => Ok(Nil())
        case Cons(ArrayEntry(i, e), rest) => eval(v_P, guarded, fuel, env, e) match {
            case Ok(v) => eval_entries(v_P, guarded, fuel, env, rest) match {
              case Ok(vs) => Ok(Cons(ArrayEntryValue(i, v), vs))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
      })

    def entry_at(es: List[ArrayEntryValue], i: BigInt, d: Value): Value =
      ((es) match {
        case Nil() => d
        case Cons(ArrayEntryValue(j, v), rest) => (if ((i == j)) {
            v
          } else {
            entry_at(rest, i, d)
          })
      })

    def array_fill(i: BigInt, n: BigInt, d: Value, es: List[ArrayEntryValue]): List[Value] =
      (if ((n <= i)) {
        Nil()
      } else {
        Cons(entry_at(es, i, d), array_fill((i + BigInt(1)), n, d, es))
      })

    def array_get(vs: List[Value], i: BigInt): Result[Value] =
      ((vs) match {
        case Nil() => Stuck()
        case Cons(v, rest) => (if ((i == BigInt(0))) {
            Ok(v)
          } else {
            array_get(rest, (i - BigInt(1)))
          })
      })

    def array_set(vs: List[Value], i: BigInt, v: Value): Result[List[Value]] =
      ((vs) match {
        case Nil() => Stuck()
        case Cons(w, rest) => (if ((i == BigInt(0))) {
            Ok(Cons(v, rest))
          } else {
            array_set(rest, (i - BigInt(1)), v) match {
              case Ok(ws) => Ok(Cons(w, ws))
              case Stuck() => Stuck()
              case OutOfFuel() => OutOfFuel()
            }
          })
      })

    def values_length(vs: List[Value]): BigInt =
      ((vs) match {
        case Nil() => BigInt(0)
        case Cons(_, rest) => (BigInt(1) + values_length(rest))
      })

    def int_max(vs: List[Value]): Result[Value] =
      ((vs) match {
        case Cons(IntV(x), Nil()) => Ok(IntV(x))
        case Cons(IntV(x), rest) => int_max(rest) match {
            case Ok(m) => ((m) match {
              case IntV(y) => Ok(IntV((if ((x < y)) {
                  y
                } else {
                  x
                })))
              case _ => Stuck()
            })
            case Stuck() => Stuck()
            case OutOfFuel() => OutOfFuel()
          }
        case _ => Stuck()
      })

    def occurs_free_array_entries(x: Id, es: List[ArrayEntry]): Boolean =
      ((es) match {
        case Nil() => false
        case Cons(ArrayEntry(_, v), rest) => (occurs_free(x, v) || occurs_free_array_entries(x, rest))
      })

    def occurs_free_cases(x: Id, cs: List[MatchCase]): Boolean =
      ((cs) match {
        case Nil() => false
        case Cons(MatchCase(p, g, r), rest) => (occurs_free_pattern(x, p) || ((!(mem_id(x, pattern_ids(p, Nil()))) && (occurs_free_guard(x, g) || occurs_free(x, r))) || occurs_free_cases(x, rest)))
      })

    def occurs_free_guard(x: Id, g: Option[Expr]): Boolean =
      ((g) match {
        case None() => false
        case Some(e) => occurs_free(x, e)
      })

    def pattern_ids(p: Pattern, acc: List[Id]): List[Id] =
      ((p) match {
        case WildcardPattern(b) => binder_ids(b, acc)
        case ADTPattern(b, _, subs) => binder_ids(b, patterns_ids(subs, acc))
        case TuplePattern(b, subs) => binder_ids(b, patterns_ids(subs, acc))
        case LiteralPattern(b, _) => binder_ids(b, acc)
        case AlternativePattern(b, _) => binder_ids(b, acc)
        case RefinementPattern(under, _, _) => pattern_ids(under, acc)
        case UnapplyPattern(b, _, _, _, _, _, _, _, subs) => binder_ids(b, patterns_ids(subs, acc))
      })

    def patterns_ids(ps: List[Pattern], acc: List[Id]): List[Id] =
      ((ps) match {
        case Nil() => acc
        case Cons(p, rest) => pattern_ids(p, patterns_ids(rest, acc))
      })

    def binder_ids(b: Option[Id], acc: List[Id]): List[Id] =
      ((b) match {
        case None() => acc
        case Some(y) => Cons(y, acc)
      })

    def occurs_free_pattern(x: Id, p: Pattern): Boolean =
      ((p) match {
        case WildcardPattern(_) => false
        case ADTPattern(_, _, subs) => occurs_free_patterns(x, subs)
        case TuplePattern(_, subs) => occurs_free_patterns(x, subs)
        case LiteralPattern(_, lit) => occurs_free(x, lit)
        case AlternativePattern(_, subs) => occurs_free_patterns(x, subs)
        case RefinementPattern(under, y, pred) => (occurs_free_pattern(x, under) || (!((x == y)) && occurs_free(x, pred)))
        case UnapplyPattern(_, recs, _, tps, _, is_empty_tps, _, get_tps, subs) => (occurs_free_exprs(x, recs) || (occurs_free_types(x, tps) || (occurs_free_types(x, is_empty_tps) || (occurs_free_types(x, get_tps) || occurs_free_patterns(x, subs)))))
      })

    def occurs_free_patterns(x: Id, ps: List[Pattern]): Boolean =
      ((ps) match {
        case Nil() => false
        case Cons(p, rest) => (occurs_free_pattern(x, p) || occurs_free_patterns(x, rest))
      })

    def pair_array_entries(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], es: List[ArrayEntry], fs: List[ArrayEntry]): Option[List[IdPair]] =
      ((es) match {
        case Nil() => ((fs) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(ArrayEntry(i, e), es2) => ((fs) match {
            case Cons(ArrayEntry(j, g), fs2) => join_pairs(pairs_if((i == j)), join_pairs(pair_expr(tys1, tys2, rho, e, g), pair_array_entries(tys1, tys2, rho, es2, fs2)))
            case _ => None()
          })
      })

    def pair_binder(b: Option[Id], c: Option[Id], rho: List[IdPair]): List[IdPair] =
      ((b) match {
        case Some(x) => ((c) match {
            case Some(y) => Cons(IdPair(x, y), rho)
            case _ => rho
          })
        case _ => rho
      })

    def binder_pairs(p: Pattern, q: Pattern, rho: List[IdPair]): List[IdPair] =
      ((p) match {
        case WildcardPattern(b) => ((q) match {
            case WildcardPattern(c) => pair_binder(b, c, rho)
            case _ => rho
          })
        case ADTPattern(b, _, subs) => ((q) match {
            case ADTPattern(c, _, subs2) => pair_binder(b, c, binders_pairs(subs, subs2, rho))
            case _ => rho
          })
        case TuplePattern(b, subs) => ((q) match {
            case TuplePattern(c, subs2) => pair_binder(b, c, binders_pairs(subs, subs2, rho))
            case _ => rho
          })
        case LiteralPattern(b, _) => ((q) match {
            case LiteralPattern(c, _) => pair_binder(b, c, rho)
            case _ => rho
          })
        case AlternativePattern(b, _) => ((q) match {
            case AlternativePattern(c, _) => pair_binder(b, c, rho)
            case _ => rho
          })
        case RefinementPattern(under, _, _) => ((q) match {
            case RefinementPattern(under2, _, _) => binder_pairs(under, under2, rho)
            case _ => rho
          })
        case UnapplyPattern(b, _, _, _, _, _, _, _, subs) => ((q) match {
            case UnapplyPattern(c, _, _, _, _, _, _, _, subs2) => pair_binder(b, c, binders_pairs(subs, subs2, rho))
            case _ => rho
          })
      })

    def binders_pairs(ps: List[Pattern], qs: List[Pattern], rho: List[IdPair]): List[IdPair] =
      ((ps) match {
        case Cons(p, ps2) => ((qs) match {
            case Cons(q, qs2) => binder_pairs(p, q, binders_pairs(ps2, qs2, rho))
            case _ => rho
          })
        case _ => rho
      })

    def same_binder(b: Option[Id], c: Option[Id]): Boolean =
      ((b) match {
        case None() => ((c) match {
            case None() => true
            case _ => false
          })
        case Some(_) => ((c) match {
            case Some(_) => true
            case _ => false
          })
      })

    def pair_pattern(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], p: Pattern, q: Pattern): Option[List[IdPair]] =
      ((p) match {
        case WildcardPattern(b) => ((q) match {
            case WildcardPattern(c) => pairs_if(same_binder(b, c))
            case _ => None()
          })
        case ADTPattern(b, id1, subs1) => ((q) match {
            case ADTPattern(c, id2, subs2) => join_pairs(pairs_if((same_binder(b, c) && (id1 == id2))), pair_patterns(tys1, tys2, rho, subs1, subs2))
            case _ => None()
          })
        case TuplePattern(b, subs1) => ((q) match {
            case TuplePattern(c, subs2) => join_pairs(pairs_if(same_binder(b, c)), pair_patterns(tys1, tys2, rho, subs1, subs2))
            case _ => None()
          })
        case LiteralPattern(b, lit1) => ((q) match {
            case LiteralPattern(c, lit2) => join_pairs(pairs_if(same_binder(b, c)), pair_expr(tys1, tys2, rho, lit1, lit2))
            case _ => None()
          })
        case AlternativePattern(b, subs1) => ((q) match {
            case AlternativePattern(c, subs2) => join_pairs(pairs_if(same_binder(b, c)), pair_patterns(tys1, tys2, rho, subs1, subs2))
            case _ => None()
          })
        case RefinementPattern(under1, x1, pred1) => ((q) match {
            case RefinementPattern(under2, x2, pred2) => join_pairs(pair_pattern(tys1, tys2, rho, under1, under2), pair_expr(tys1, tys2, Cons(IdPair(x1, x2), rho), pred1, pred2))
            case _ => None()
          })
        case UnapplyPattern(b, recs1, id1, tps1, ie1, iet1, get1, gett1, subs1) => ((q) match {
            case UnapplyPattern(c, recs2, id2, tps2, ie2, iet2, get2, gett2, subs2) => join_pairs(pairs_if((same_binder(b, c) && ((id1 == id2) && ((ie1 == ie2) && (get1 == get2))))), join_pairs(pair_types(tys1, tys2, rho, tps1, tps2), join_pairs(pair_types(tys1, tys2, rho, iet1, iet2), join_pairs(pair_types(tys1, tys2, rho, gett1, gett2), join_pairs(pair_exprs(tys1, tys2, rho, recs1, recs2), pair_patterns(tys1, tys2, rho, subs1, subs2))))))
            case _ => None()
          })
      })

    def pair_patterns(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], ps: List[Pattern], qs: List[Pattern]): Option[List[IdPair]] =
      ((ps) match {
        case Nil() => ((qs) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(p, ps2) => ((qs) match {
            case Cons(q, qs2) => join_pairs(pair_pattern(tys1, tys2, rho, p, q), pair_patterns(tys1, tys2, rho, ps2, qs2))
            case _ => None()
          })
      })

    def pair_guard(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], g: Option[Expr], h: Option[Expr]): Option[List[IdPair]] =
      ((g) match {
        case None() => ((h) match {
            case None() => Some(Nil())
            case _ => None()
          })
        case Some(e) => ((h) match {
            case Some(f) => pair_expr(tys1, tys2, rho, e, f)
            case _ => None()
          })
      })

    def pair_cases(tys1: List[TypeBinding], tys2: List[TypeBinding], rho: List[IdPair], cs: List[MatchCase], ds: List[MatchCase]): Option[List[IdPair]] =
      ((cs) match {
        case Nil() => ((ds) match {
            case Nil() => Some(Nil())
            case _ => None()
          })
        case Cons(MatchCase(p, g, r), cs2) => ((ds) match {
            case Cons(MatchCase(q, h, s), ds2) => {
                val inner = binder_pairs(p, q, rho)
                join_pairs(pair_pattern(tys1, tys2, rho, p, q), join_pairs(pair_guard(tys1, tys2, inner, g, h), join_pairs(pair_expr(tys1, tys2, inner, r, s), pair_cases(tys1, tys2, rho, cs2, ds2))))
              }
            case _ => None()
          })
      })

    def respects_has_type(v_P: Program, env: Env, x: Id, v: Value, tpe: Type, env2: Env, y: Id, w: Value, tpe2: Type): Boolean =
      (!((equiv_value(v, w) && equiv_value(ClosureV(Cons(Param(x, tpe), Nil()), UnitLiteral(), env), ClosureV(Cons(Param(y, tpe2), Nil()), UnitLiteral(), env2)))) || (has_type(v_P, env, v, tpe) == has_type(v_P, env2, w, tpe2)))

    /** `admits` in the semantics, which declares it without defining it: its user gives it. */
    def admits(v_P: Program, t: Type, v: Value): Boolean
  }
}
