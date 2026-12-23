import stainless.lang._

object EqualsWithoutLaws {
  class Q(val x: BigInt, val y: BigInt) {
    override def equals(that: Any): Boolean = that match {
      case q: Q => x == q.x
      case _ => false
    }
  }

  // The laws are those of another class
  class R(val x: BigInt) extends EqualsLaws[Q] {
    override def equals(that: Any): Boolean = that match {
      case r: R => x == r.x
      case _ => false
    }
  }

  // A subclass shares the laws of its parent
  sealed abstract class Base extends EqualsLaws[Base] {
    override def equals(that: Any): Boolean = that.isInstanceOf[Base]
  }
  class Derived(val n: BigInt) extends Base {
    override def equals(that: Any): Boolean = that.isInstanceOf[Derived]
  }
}
