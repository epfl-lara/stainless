import stainless.lang._
import stainless.collection._

// A value of a concrete instance of a generic sort that is passed both to a generic position and to `Any`
// is converted to the same erased instance twice. Both conversions must be the same function, otherwise
// showing that they agree needs induction over the list.
object SharedTypeEncodingConversions {
  case class Box[T](xs: List[T])

  def same(x: Any, y: Any): Boolean = x == y

  def sameBoxes[T](a: Box[T], b: Box[T]): Boolean = same(a, b)

  def sameLists[T](a: List[T], b: List[T]): Boolean = same(a, b)

  def boxes(a: Box[BigInt], b: Box[BigInt]): Unit = {
    assert(sameBoxes(a, b) == same(a, b))
  }

  def lists(a: List[BigInt], b: List[BigInt]): Unit = {
    assert(sameLists(a, b) == same(a, b))
  }
}
