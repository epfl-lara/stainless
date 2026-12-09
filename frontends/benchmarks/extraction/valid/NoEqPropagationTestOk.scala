import stainless.lang.*
import stainless.collection.*
import stainless.annotation.*

// `@noeq` does not spread beyond the classes that may compare a `@noeq` type
object NoEqPropagationTestOk:
  // The fields of the descendants of a `@noeq` class can be compared
  @noeq sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  case class Tagged(tag: Any) extends Shape

  def circles(c1: Circle, c2: Circle): Boolean = c1.r == c2.r

  // A recursive class without `@noeq` types stays an equality type
  sealed abstract class Tree
  case class Leaf(v: BigInt) extends Tree
  case class Branch(l: Tree, r: Tree) extends Tree

  def trees(t1: Tree, t2: Tree): Boolean = t1 == t2

  // Mutually recursive classes without `@noeq` types
  case class Even(next: Option[Odd])
  case class Odd(next: Even)

  def evens(e1: Even, e2: Even): Boolean = e1 == e2

  // A field whose type is a type parameter that is not `@noeq`
  case class G[T](x: T, xs: List[T])

  def gs(g1: G[BigInt], g2: G[BigInt]): Boolean = g1 == g2

  // A class with a function field: functions are not compared through the fields of a class
  case class F(f: BigInt => BigInt, n: BigInt)

  def sameN(f1: F, f2: F): Boolean = f1.n == f2.n

  // A class made `@noeq` by propagation can instantiate a `@noeq` type parameter (`@mutable` too, as `Any` is a
  // mutable type)
  case class Holder(s: Shape)

  def first[@mutable @noeq T](x: T, y: T): T = x

  def firstHolder(h: Holder): Holder = first(h, h)
