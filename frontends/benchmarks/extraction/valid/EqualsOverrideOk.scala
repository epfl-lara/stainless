import stainless.lang.*
import stainless.annotation.*
import stainless.collection.*

// What is accepted when a class overrides `equals` (see `extraction/invalid/EqualsOverride` for what is rejected).
// Only a class that is not a case class can do so (see `extraction/invalid/EqualsOverrideCaseClass`)
object EqualsOverrideOk:
  class Q(val x: BigInt, val y: BigInt) extends EqualsLaws[Q]:
    override def equals(that: Any): Boolean = that match
      case q: Q => x == q.x
      case _ => false

  // `==` calls `equals`, as the JVM does
  def direct(q1: Q, q2: Q): Boolean = q1 == q2

  def different(q1: Q, q2: Q): Boolean = q1 != q2

  // The class can be mutable
  class P(var x: BigInt, val y: BigInt) extends EqualsLaws[P]:
    override def equals(that: Any): Boolean = that match
      case p: P => x == p.x
      case _ => false

  def plain(p1: P, p2: P): Boolean = p1 == p2

  // A class inherits the `equals` of its ancestors
  sealed trait Base extends EqualsLaws[Base]:
    override def equals(that: Any): Boolean = that.isInstanceOf[Base]

  class Derived(val n: BigInt) extends Base

  def inherited(d1: Derived, d2: Derived): Boolean = d1 == d2

  def parent(b1: Base, b2: Base): Boolean = b1 == b2

  // `LArray` overrides `equals` to compare the elements
  def arrays(a1: LArray[BigInt], a2: LArray[BigInt]): Boolean = a1 == a2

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
  class Dog(val name: BigInt) extends Animal with EqualsLaws[Dog]:
    override def equals(that: Any): Boolean = that.isInstanceOf[Dog]
  case class Cat(name: BigInt) extends Animal

  def cats(c1: Cat, c2: Cat): Boolean = c1.name == c2.name

  // An `equals` that does not take `Any` is an overload, not an override: `==` does not call it
  case class R(x: BigInt):
    def equals(that: R): Boolean = x == that.x

  def overload(r1: R, r2: R): Boolean = r1 == r2
