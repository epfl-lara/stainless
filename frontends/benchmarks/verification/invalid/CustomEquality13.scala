import stainless.lang._

// `equals` is not reflexive: the lemma that Stainless generates for it does not hold
object CustomEquality13 {
  class Strict(val x: BigInt) {
    override def equals(that: Any): Boolean = that match {
      case s: Strict => x < s.x
      case _ => false
    }
  }
}
