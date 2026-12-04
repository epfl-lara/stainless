import stainless.lang.*
import stainless.collection.*
import stainless.annotation.*

object ComparedTypeOk:
  def lists(a: List[Int], b: List[Int]): Boolean = a == b

  // The least upper bound is one of the types written in the program
  def options(a: Option[Int], b: Some[Int]): Boolean = a == b

  // A `@noeq` type parameter can be instantiated with `Any`, also in the type at which values are compared: `D`
  // holds no value of `T`, so its values are equal on the JVM as for Stainless
  case class D[@noeq T]()

  def phantoms(a: D[Int], b: D[Byte]): Boolean = a == b
