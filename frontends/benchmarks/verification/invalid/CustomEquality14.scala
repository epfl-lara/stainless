import stainless.lang._

// `equals` is reflexive and transitive, but not symmetric: the law of `EqualsLaws` does not hold
object CustomEquality14 {
  class AtMost(val x: BigInt) extends EqualsLaws[AtMost] {
    override def equals(that: Any): Boolean = that match {
      case a: AtMost => x <= a.x
      case _ => false
    }
  }
}
