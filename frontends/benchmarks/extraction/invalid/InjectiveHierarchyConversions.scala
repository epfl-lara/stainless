import stainless.lang._

// From #2043, which compares values through `Any`: `==` on `Any` is not supported (see `EqualityCheck`), so it is
// rejected.
// The conversions of parametric hierarchies, which aren't sorts, are injective too. Two open hierarchies
// make both of them hierarchies (an unknown subclass may extend both), with unknown objects.
object InjectiveHierarchyConversions {
  abstract class Tree[T]
  case class Leaf[T](x: T) extends Tree[T]
  case class Bin[T](l: Tree[T], r: Tree[T]) extends Tree[T]

  abstract class Other[T]
  case class O[T](x: T) extends Other[T]

  case class Holder[T](t: Tree[T], n: BigInt)

  def eqAny(x: Any, y: Any): Boolean = x == y

  def trees(a: Tree[BigInt], b: Tree[BigInt]): Unit = {
    assert(eqAny(a, b) == (a == b))
  }

  def holders(a: Holder[BigInt], b: Holder[BigInt]): Unit = {
    assert(eqAny(a, b) == (a == b))
  }

  def tuples(a: (Tree[BigInt], Boolean), b: (Tree[BigInt], Boolean)): Unit = {
    assert(eqAny(a, b) == (a == b))
  }
}
