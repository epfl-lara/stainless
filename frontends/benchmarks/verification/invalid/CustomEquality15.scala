import stainless.lang._

// `equals` is reflexive and symmetric, but not transitive: the law of `EqualsLaws` does not hold
object CustomEquality15 {
  class Near(val x: BigInt) extends EqualsLaws[Near] {
    override def equals(that: Any): Boolean = that match {
      case n: Near => x - n.x <= 1 && n.x - x <= 1
      case _ => false
    }
  }
}
