import stainless.lang.*
import stainless.annotation.*

object ArrayEquality:
  // Arrays are compared by reference on the JVM, so `same(a, a.clone())` is false at runtime
  def same[@mutable T](x: T, y: T): Boolean = x == y

  def direct(a: Array[Int], b: Array[Int]): Boolean = a == b

  def viaCall(a: Array[Int]): Boolean = same(a, a.clone())

  // The equality of a case class compares its array fields by reference too
  case class Buffer(data: Array[Int], size: Int)

  def buffers(b1: Buffer, b2: Buffer): Boolean = b1 == b2

  def nested(a: Array[Array[Int]], b: Array[Array[Int]]): Boolean = a == b

  case class Box[@mutable T](v: T)

  def box(a: Array[Int]): Box[Array[Int]] = Box(a)
