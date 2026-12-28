import stainless.lang._

// Equal values for the user-defined `equals` are not interchangeable
object CustomEquality04 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def test(a: Tagged, b: Tagged): Unit = {
    require(a == b)
    assert(a.tag == b.tag)
  }
}
