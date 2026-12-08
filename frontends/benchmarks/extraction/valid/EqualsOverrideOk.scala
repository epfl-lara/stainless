import stainless.lang.*
import stainless.annotation.*

// What remains accepted when a class overrides `equals`
object EqualsOverrideOk:
  case class Q(x: BigInt, y: BigInt):
    override def equals(that: Any): Boolean = that match
      case Q(x2, _) => x == x2
      case _ => false

  // Calling `equals` directly, and comparing the fields
  def callEquals(q1: Q, q2: Q): Boolean = q1.equals(q2)

  def sameFields(q1: Q, q2: Q): Boolean = q1.x == q2.x && q1.y == q2.y

  // Through a field of a class holding one
  case class Holder(q: Q, n: BigInt)

  def holders(h1: Holder, h2: Holder): Boolean = h1.q.equals(h2.q) && h1.n == h2.n

  // A class that overrides `equals` can instantiate a `@noeq` type parameter
  case class Box[@noeq T](v: T)

  def box(q: Q): Box[Q] = Box(q)

  def first[@noeq T](x: T, y: T): T = x

  def firstQ(q: Q): Q = first(q, q)

  // A class that overrides `equals` can extend a `@noeq` class, whose descendants compare their fields
  @noeq sealed trait Animal
  case class Dog(name: BigInt) extends Animal:
    override def equals(that: Any): Boolean = that.isInstanceOf[Dog]
  case class Cat(name: BigInt) extends Animal

  def cats(c1: Cat, c2: Cat): Boolean = c1.name == c2.name

  // An `equals` that does not take `Any` is an overload, not an override: `==` does not call it
  case class R(x: BigInt):
    def equals(that: R): Boolean = x == that.x

  def overload(r1: R, r2: R): Boolean = r1 == r2
