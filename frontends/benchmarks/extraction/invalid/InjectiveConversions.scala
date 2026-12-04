import stainless.lang._
import stainless.collection._

// From #2043, which compares values through `Any`: `==` on `Any` is not supported (see `EqualityCheck`), so it is
// rejected.
// Values that are passed to `Any` are converted to their erased instance, which boxes their components.
// Equal conversions come from equal values, which the solver knows without induction.
object InjectiveConversions {
  case class Box[T](x: T, xs: List[T])

  def eqAny(x: Any, y: Any): Boolean = x == y

  def lists(xs: List[BigInt], ys: List[BigInt]): Unit = {
    assert(eqAny(xs, ys) == (xs == ys))
  }

  def tuples(xs: List[(BigInt, Boolean)], ys: List[(BigInt, Boolean)]): Unit = {
    assert(eqAny(xs, ys) == (xs == ys))
  }

  def nested(xs: List[List[BigInt]], ys: List[List[BigInt]]): Unit = {
    assert(eqAny(xs, ys) == (xs == ys))
  }

  def boxes(a: Box[BigInt], b: Box[BigInt]): Unit = {
    assert(eqAny(a, b) == (a == b))
  }

  def generic[T](a: Box[T], b: Box[T]): Unit = {
    assert(eqAny(a, b) == (a == b))
  }
}
