import stainless.lang._
import stainless.collection._

// A type pattern whose type arguments are wildcards is checkable at runtime: it only tests the class
object WildcardTypePatterns {
  sealed abstract class A
  case class C() extends A
  case class Box[X](x: X) extends A

  case class Elems[T](xs: List[T]) {
    // The equality of values of any instance, as `equals` would define it
    def same(other: Any): Boolean = other match {
      case that: Elems[?] => (xs: Any) == (that.xs: Any)
      case _ => false
    }
  }

  def isBox(a: A): Boolean = a match {
    case b: Box[?] => true
    case _ => false
  }

  def isElems(x: Any): Boolean = x match {
    case _: Elems[u] => true
    case _ => false
  }

  def anyBox(b: Box[Boolean], c: Box[BigInt]): Unit = {
    assert(isBox(b) && isBox(c) && !isBox(C()))
  }

  def anyElems(a: Elems[Boolean], b: Elems[BigInt]): Unit = {
    assert(isElems(a) && isElems(b) && !isElems(Box(true)))
  }

  def sameIff[T](a: Elems[T], b: Elems[T]): Unit = {
    assert(a.same(b) == (a.xs == b.xs))
  }

  def sameEmpty(a: Elems[BigInt], b: Elems[Boolean]): Unit = {
    require(a.xs.isEmpty && b.xs.isEmpty)
    assert(a.same(b))
  }

  def notSame(a: Elems[BigInt], b: Elems[Boolean]): Unit = {
    require(a.xs.nonEmpty)
    assert(!a.same(b))
  }
}
