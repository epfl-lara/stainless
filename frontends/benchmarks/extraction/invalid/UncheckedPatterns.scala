import stainless.lang._
// Type tests in patterns that the JVM erases are rejected, as `isInstanceOf` ones are (see i665)
object UncheckedPatterns {
  sealed abstract class A
  case class C() extends A
  case class Box[X](x: X) extends A
  case class Pair(a: A, b: Any) extends A
  case class Typed2(b: Box[BigInt]) extends A
  def bad1(a: A): Boolean = a match {
    case b: Box[BigInt] => true
    case _ => false
  }
  def bad2(a: A): Boolean = a match {
    case Pair(q: Box[BigInt], _) => true
    case _ => false
  }
  def bad3(a: A): Boolean = a match {
    case Pair(_, b: Box[BigInt]) => true
    case _ => false
  }
  // The tests that the JVM can check are accepted
  def ok1(a: A): Boolean = a match {
    case Pair(_, s @ (_: C)) => true
    case Typed2(Box(x)) => x > 0
    case b: Box[?] => true
    case _ => false
  }
  def ok2(b: Box[BigInt]): Boolean = b match {
    case c: Box[BigInt] => true
  }
}
