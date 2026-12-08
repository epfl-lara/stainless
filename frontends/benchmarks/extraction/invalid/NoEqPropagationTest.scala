import stainless.lang.*
import stainless.annotation.*

// `@noeq` spreads to the classes holding a `@noeq` type in a field, and to the descendants of a `@noeq` class
object NoEqPropagationTest:
  // A chain of fields, with the classes declared before the ones they hold
  case class A(b: B)
  case class B(c: C)
  case class C(x: Any)

  def chain(a1: A, a2: A): Boolean = a1 == a2

  // A field whose type is `@noeq`, and compared at the type of a descendant
  @noeq sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  case class Tagged(tag: Any) extends Shape
  case class Holder(s: Shape)

  def holders(h1: Holder, h2: Holder): Boolean = h1 == h2

  def circles(c1: Circle, c2: Circle): Boolean = c1 == c2

  // A recursive class: `Branch` is `@noeq` because of `Tree`, and because of its fields
  @noeq sealed abstract class Tree
  case class Leaf(v: BigInt) extends Tree
  case class Branch(l: Tree, r: Tree) extends Tree

  def branches(b1: Branch, b2: Branch): Boolean = b1 == b2

  // A class that is not a case class, held in a field
  class Plain(val x: BigInt)
  case class PlainHolder(p: Plain)

  def plains(p1: PlainHolder, p2: PlainHolder): Boolean = p1 == p2

  // A float in a tuple, in a field
  case class Point(coords: (BigInt, Double))

  def points(p1: Point, p2: Point): Boolean = p1 == p2

  // A `@noeq` type parameter in a field
  case class Wrapper[@noeq T](t: T)

  def wrappers(w1: Wrapper[BigInt], w2: Wrapper[BigInt]): Boolean = w1 == w2

  // A class made `@noeq` by propagation cannot instantiate a type parameter that is not `@noeq`
  def same[T](x: T, y: T): Boolean = x == y

  def sameA(a: A): Boolean = same(a, a)
