import stainless.lang._

// `==` on a class calls its user-defined `equals`
object CustomEquality03 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Tagged(1, 0) == Tagged(1, 5))
    assert(Tagged(1, 0) != Tagged(2, 0))
    assert(Tagged(1, 0).equals(Tagged(1, 5)))
  }

  def symmetric(a: Tagged, b: Tagged): Unit = {
    require(a == b)
    assert(b == a)
  }
}
