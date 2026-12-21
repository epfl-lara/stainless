import stainless.lang._

// The precondition of a user-defined `equals` is checked where `==` calls it

object CustomEquality12 {
  class Positive(val x: Int) extends EqualsLaws[Positive] {
    override def equals(that: Any): Boolean = {
      require(x > 0)
      that match {
        case p: Positive => x == p.x
        case _ => false
      }
    }
  }

  def test(a: Positive, b: Positive): Boolean = a == b
}
