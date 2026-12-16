import stainless.lang._

// `equals` is reflexive and transitive, but not symmetric: the lemma that Stainless generates for it does not hold
object CustomEquality14 {
  class AtMost(val x: BigInt) {
    override def equals(that: Any): Boolean = that match {
      case a: AtMost => x <= a.x
      case _ => false
    }
  }
}
