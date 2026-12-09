import stainless.lang.*
import stainless.annotation.*

// Arrays are @noeq, and so are the classes that hold one, directly or through other classes or descendants
object ArrayNoEq:
  case class Buffer(data: Array[Int], size: Int)

  // A class holding a class that holds an array
  case class Outer(buffer: Buffer, id: BigInt)

  def outers(o1: Outer, o2: Outer): Boolean = o1 == o2

  // A class that holds an array cannot extend a class that is not `@noeq`
  sealed abstract class Store
  case class ArrayStore(a: Array[Int]) extends Store
  case class EmptyStore() extends Store

  def stores(s1: Store, s2: Store): Boolean = s1 == s2

  // A class holding an array cannot instantiate a type parameter that is not @noeq
  case class Box[@mutable T](v: T)

  def box(b: Buffer): Box[Buffer] = Box(b)

  def same[@mutable T](x: T, y: T): Boolean = x == y

  def sameBuffers(b: Buffer): Boolean = same(b, b)

  // Arrays in tuples
  def tuples(p1: (Array[Int], Int), p2: (Array[Int], Int)): Boolean = p1 == p2
