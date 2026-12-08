import stainless.annotation.*
import stainless.lang.*
import stainless.collection.*

object NoEqClass:
  @noeq case class Handle(id: BigInt)

  def direct(h1: Handle, h2: Handle): Boolean = h1 == h2

  // A class holding a `@noeq` class cannot be compared either
  case class Pair(h: Handle, n: BigInt)

  def viaField(p1: Pair, p2: Pair): Boolean = p1 == p2

  // A `@noeq` class can only be passed for a `@noeq` type parameter
  def same[T](x: T, y: T): Boolean = x == y

  def viaTypeParam(h: Handle): Boolean = same(h, h)

  def inList(h: Handle): List[Handle] = List(h)

  def inSet(h: Handle): Set[Handle] = Set(h)

  // The descendants of a `@noeq` class are `@noeq`
  @noeq sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  @noeq case class Opaque(id: BigInt) extends Shape

  def shapes(s1: Shape, s2: Shape): Boolean = s1 == s2

  def circles(c1: Circle, c2: Circle): Boolean = c1 == c2

  @noeq case class Box[T](t: T)

  def boxes(b1: Box[BigInt], b2: Box[BigInt]): Boolean = b1 == b2
