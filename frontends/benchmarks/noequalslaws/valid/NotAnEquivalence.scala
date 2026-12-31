import stainless.lang._

// With `--equals-laws=false`, a class that overrides `equals` does not have to extend `EqualsLaws`: `equals` does
// not have to be an equivalence relation, and `==` is only a call to it
object NotAnEquivalence {
  class AtMost(val x: BigInt) {
    override def equals(that: Any): Boolean = that match {
      case a: AtMost => x <= a.x
      case _ => false
    }
  }

  def test(): Unit = {
    assert(new AtMost(1) == new AtMost(2))
    assert(new AtMost(2) != new AtMost(1))
  }
}
