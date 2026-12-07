import stainless.annotation.*

// An abstract type member that is an equality type cannot be defined as a `@noeq` type, whether or not a method
// that mentions the member is overridden: the methods of the declaring class may compare its values
object TypeMemberNoEq:
  abstract class Cmp:
    type M
    def cmp(a: M, b: M): Boolean = a == b

  case class AnyCmp() extends Cmp:
    type M = Any

  case class DoubleCmp() extends Cmp:
    type M = Double

  class Plain(val x: BigInt)

  case class PlainCmp() extends Cmp:
    type M = Plain

  case class ArrayCmp() extends Cmp:
    type M = Array[Int]

  // Through a tuple
  case class TupleCmp() extends Cmp:
    type M = (BigInt, Double)

  // With a `@noeq` type parameter of the subclass
  case class ParamCmp[@noeq T]() extends Cmp:
    type M = T

  // The member is declared by a trait that is not the first parent
  abstract class Base
  trait CmpTrait:
    type N
    def cmp(a: N, b: N): Boolean = a == b

  case class Second() extends Base with CmpTrait:
    type N = Double

  // An intermediate class may annotate the member, but it remains an equality type for the declaring class
  abstract class Middle extends Cmp:
    @noeq type M

  case class Bottom() extends Middle:
    type M = Double

  // 1 == (1: Byte) on the JVM, while values of different types are never equal for Stainless
  def unsound(): Unit =
    val one: Byte = 1
    assert(!AnyCmp().cmp(one, 1))
