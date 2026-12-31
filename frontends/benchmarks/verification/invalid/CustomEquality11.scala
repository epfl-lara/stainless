import stainless.lang._

// Equal values for the user-defined `equals` may give different results when passed to a function
object CustomEquality11 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def weight(t: Tagged): Int = t.tag

  def test(a: Tagged, b: Tagged): Unit = {
    require(a == b)
    assert(weight(a) == weight(b))
  }
}
