// The table of https://github.com/epfl-lara/stainless/issues/1821 (see also #1483), formerly a false-valid
// benchmark: Stainless proved each assertion, which states the value that it gave to the equality, but the
// ones marked "JVM: ..." fail at runtime. Each equality is now rejected.
import stainless.annotation.*
import stainless.lang.*

object AnyEq:
  def byteInt(): Unit =
    val a: Any = (5: Byte)
    val b: Any = 5
    assert((a == b) == false) // JVM: true

  def charInt(): Unit =
    val a: Any = 'a'
    val b: Any = 97
    assert((a == b) == false) // JVM: true

  def bigIntInt(): Unit =
    val a: Any = BigInt(5)
    val b: Any = 5
    assert((a == b) == false) // JVM: true

  def tuples(): Unit =
    val a: Any = (1, 2)
    val b: Any = ((1: Byte), (2: Short))
    assert((a == b) == false) // JVM: true

  def eq[@mutable T](x: T, y: T) = x == y

  def typeParam(): Unit = assert(eq[Any](5: Byte, 5) == false) // JVM: true

  case class CA(a: Any)

  def caseClassField(): Unit = assert((CA(5: Byte) == CA(5)) == false) // JVM: true

  def nanAny(): Unit =
    val a: Any = Double.NaN
    val b: Any = Double.NaN
    assert((a == b) == true) // JVM: false

  def zeroAny(): Unit =
    val a: Any = 0.0
    val b: Any = -0.0
    assert((a == b) == false) // JVM: true

  class P(val x: Int)
  def plainClass(): Unit = assert((new P(1) == new P(1)) == true) // JVM: false

  class Q(val x: Int, val y: Int) extends EqualsLaws[Q]:
    override def equals(that: Any): Boolean = that match
      case q: Q => x == q.x
      case _ => false

  def customEquals(): Unit = assert((Q(1, 2) == Q(1, 3)) == false) // JVM: true; accepted, `==` calls `equals`

  // Cases on which Stainless and the JVM agree, rejected all the same as they compare values of type `Any` (the
  // agreeing case that compares no `Any`, upcast, is verification/valid/AnyEqualityUpcast.scala)
  sealed abstract class D1
  case class C1(x: Int) extends D1
  case class E1(x: Int) extends D1

  def sameInt(): Unit =
    val a: Any = 2
    val b: Any = 2
    assert((a == b) == true)

  def siblings(): Unit =
    val a: Any = C1(1)
    val b: Any = E1(1)
    assert((a == b) == false)
