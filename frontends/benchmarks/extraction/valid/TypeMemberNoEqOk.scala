import stainless.annotation.*

object TypeMemberNoEqOk:
  // An equality type member can be defined as any type that does not reach a `@noeq` type
  abstract class Cmp:
    type M
    def cmp(a: M, b: M): Boolean = a == b

  case class IntCmp() extends Cmp:
    type M = BigInt

  case class Pt(x: BigInt, y: BigInt)

  case class PtCmp() extends Cmp:
    type M = (Pt, Boolean)

  case class ParamCmp[T]() extends Cmp:
    type M = T

  // A `@noeq` type member can be defined as a `@noeq` type, without overriding any method
  abstract class Holder:
    @noeq type M
    def first(a: M, b: M): M = a

  case class DoubleHolder() extends Holder:
    type M = Double

  class Plain(val x: BigInt)

  case class PlainHolder() extends Holder:
    type M = Plain

  case class ParamHolder[@noeq T]() extends Holder:
    type M = T

  // A subclass may be stricter than the declaring class
  abstract class Strict extends Holder:
    type M

  case class BigIntStrict() extends Strict:
    type M = BigInt
