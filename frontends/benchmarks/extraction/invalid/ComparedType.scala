import stainless.lang.*
import stainless.collection.*

// Two values are compared at the least upper bound of their types, with the type arguments of a common class
// compared pairwise. When that type is not written in the program, its type arguments must still respect the
// `@noeq` annotations: on the JVM, `List[Int](1) == List[Byte](1)` compares the boxed elements by value.
object ComparedType:
  def lists(a: List[Int], b: List[Byte]): Boolean = a == b

  def options(a: Option[Int], b: Option[Long]): Boolean = a == b

  // Only the inner `List[Any]` instantiates the type parameter of `List` with a `@noeq` type
  def nested(a: List[List[Int]], b: List[List[Byte]]): Boolean = a == b

  case class C[T](x: T)

  def classes(a: C[Int], b: C[BigInt]): Boolean = a == b

  // In a tuple, the components are compared at `Any` directly
  def tuples(a: (BigInt, Int), b: (BigInt, Byte)): Boolean = a == b
