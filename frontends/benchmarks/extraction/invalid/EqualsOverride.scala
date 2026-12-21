import stainless.lang.*
import stainless.collection.*

object EqualsOverride:
  // `==` on `Q` calls its `equals` (see `extraction/valid/EqualsOverrideOk`), as the JVM does. The JVM also calls it
  // for the comparisons below, where Stainless would compare the fields of `Q`
  class Q(val x: BigInt, val y: BigInt) extends EqualsLaws[Q]:
    override def equals(that: Any): Boolean = that match
      case q: Q => x == q.x
      case _ => false

  // A class holding a class that overrides `equals` cannot be compared
  case class Holder(q: Q)

  def viaField(h1: Holder, h2: Holder): Boolean = h1 == h2

  // A class that overrides `equals` cannot extend a class that is not `@noeq`
  sealed trait Animal
  class Dog(val name: BigInt) extends Animal with EqualsLaws[Dog]:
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
