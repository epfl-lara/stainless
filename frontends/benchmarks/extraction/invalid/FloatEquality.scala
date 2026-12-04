import stainless.lang.*
import stainless.collection.*

object FloatEquality {
  def same[T](x: T, y: T): Boolean = x == y
  def self[T](x: T): Boolean = x == x
  def twice[T](x: T): Boolean = same(x, x)

  case class P(d: Double)

  def literal(d: Double): Boolean = d match {
    case 0.0 => true
    case _ => false
  }

  // NaN
  def nanGeneric(d: Double): Unit = { require(d.isNaN); assert(same(d, d)) }
  def nanSelf(d: Double): Unit = { require(d.isNaN); assert(self(d) == same(d, d)) }
  def nanTwice(d: Double): Unit = { require(d.isNaN); assert(twice(d) == same(d, d)) }
  def nanCaseClass(d: Double): Unit = { require(d.isNaN); assert(P(d) == P(d)) }
  def nanList(d: Double): Unit = { require(d.isNaN); assert(List(d).contains(d)) }
  def nanSet(d: Double): Unit = { require(d.isNaN); assert(Set(d).contains(d)) }

  // Signed zeros
  def zeroGeneric(): Unit = { assert(!same(0.0, -0.0)) }
  def zeroOption(): Unit = { assert(Some(0.0) != Some(-0.0)) }
  def zeroTuple(): Unit = { assert((0.0, 1) != (-0.0, 1)) }
  def zeroList(): Unit = { assert(!List(0.0).contains(-0.0)) }
  def zeroSet(): Unit = { assert(!Set(0.0).contains(-0.0)) }
  def zeroMap(): Unit = { assert(!Map(0.0 -> 1).contains(-0.0)) }
  def zeroLiteral(): Unit = { assert(!literal(-0.0)) }
}
