import stainless.lang._

// `equals` is not reflexive: the law of `EqualsLaws` does not hold
object CustomEquality13 {
  class Strict(val x: BigInt) extends EqualsLaws[Strict] {
    override def equals(that: Any): Boolean = that match {
      case s: Strict => x < s.x
      case _ => false
    }
  }
}
