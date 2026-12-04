import stainless.lang.*
import stainless.collection.*

object EqualsOverride:
  // The JVM calls the overridden `equals` for `==`, while Stainless would compare the fields
  case class Q(x: BigInt, y: BigInt):
    override def equals(that: Any): Boolean = that match
      case Q(x2, _) => x == x2
      case _ => false

  def direct(q1: Q, q2: Q): Boolean = q1 == q2

  // A class holding a class that overrides `equals` cannot be compared either
  case class Holder(q: Q)

  def viaField(h1: Holder, h2: Holder): Boolean = h1 == h2

  // A class inherits the `equals` of its ancestors
  sealed trait Base:
    override def equals(that: Any): Boolean = that.isInstanceOf[Base]

  case class Derived(n: BigInt) extends Base

  def inherited(d1: Derived, d2: Derived): Boolean = d1 == d2

  // The values of a class may be instances of a descendant that overrides `equals`
  sealed trait Animal
  case class Dog(name: BigInt) extends Animal:
    override def equals(that: Any): Boolean = that.isInstanceOf[Dog]
  case class Cat(name: BigInt) extends Animal

  def animals(a1: Animal, a2: Animal): Boolean = a1 == a2

  // A tuple compares its components structurally
  def tuples(q1: Q, q2: Q): Boolean = (q1, BigInt(0)) == (q2, BigInt(0))

  // The elements of a set and the keys of a map are compared structurally
  def inSet(s: Set[Q], q: Q): Boolean = s.contains(q)

  def mapKeys(m: Map[Q, BigInt], q: Q): BigInt = m(q)

  // A type parameter that is not `@noeq` cannot be instantiated with a class that overrides `equals`, as its
  // values may be compared, as in `List.contains`
  def same[T](x: T, y: T): Boolean = x == y

  def typeArgument(q: Q): Boolean = same(q, q)

  def lists(l: List[Q], q: Q): Boolean = l.contains(q)

  // `LArray` overrides `equals` to compare the elements
  def arrays(a1: LArray[BigInt], a2: LArray[BigInt]): Boolean = a1 == a2
