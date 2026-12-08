import stainless.annotation.*
import stainless.lang.*

object NoEqOk:
  // A `@noeq` type parameter can be instantiated with `Any` (which also counts as mutable)
  def first[@noeq @mutable T](x: T, y: T): T = x

  def any(): Boolean = first[Any](1, 2L).isInstanceOf[Int]

  def pair[@noeq @mutable T](x: T, y: T): (T, T) = (x, y)

  def anyPair(): Boolean = pair[Any](1, 2L)._1.isInstanceOf[Int]

  // A `@noeq` type parameter can be passed for another one
  def viaCall[@noeq @mutable T](x: T, y: T): T = first(x, y)

  // A `@noeq` type member can be defined as `Any`
  @noeq sealed abstract class Container:
    @noeq type Elem
    def elem: Elem

  case class AnyContainer(elem: Any) extends Container:
    type Elem = Any

  // An equality type parameter can be instantiated with any type that does not reach `Any`
  def same[T](x: T, y: T): Boolean = x == y

  def ok(): Boolean = same[(BigInt, Option[Int])]((1, None()), (1, None()))

  // An overriding method may annotate a type parameter that the overridden one does not
  abstract class Base:
    def id[T](x: T): T

  case class Impl() extends Base:
    def id[@noeq T](x: T): T = x

  // A subclass may be stricter than its parent: no `Child[Any]` can be built, so no `Parent[Any]` is a `Child`
  sealed abstract class Parent[@noeq @mutable T]

  case class Child[T](x: T) extends Parent[T]:
    def same(y: T): Boolean = x == y

  // Floats are compared with a direct `==` or with `equiv`; a class with float fields is fine if it is not compared
  def direct(x: Double, y: Double): Boolean = x == y

  def equivalent(x: Double, y: Double): Boolean = x.equiv(y)

  def bits(x: Double): Long = java.lang.Double.doubleToLongBits(x)

  case class Point(x: Double, y: Double)

  def norm(p: Point): Double = p.x * p.x + p.y * p.y

  // A `@noeq` type parameter can be instantiated with a float type
  def firstDouble(): Double = first[Double](1.0, 2.0)

  // An array is fine if it is not compared: its elements can be, and it can be passed for a `@noeq` type parameter
  case class Buffer(data: Array[Int], size: Int)

  def elements(a: Array[Int], b: Array[Int]): Boolean =
    require(a.length > 0 && b.length > 0)
    a(0) == b(0)

  def firstArray(a: Array[Int], b: Array[Int]): Array[Int] = first(a, b)

  def cell(a: Array[Int]): Cell[Array[Int]] = Cell(a)
