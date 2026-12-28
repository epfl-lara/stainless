import stainless.lang._

// A user-defined `equals` need not be transitive
object CustomEquality08 {
  class Near(val x: BigInt) extends EqualsLaws[Near] {
    override def equals(that: Any): Boolean = that match {
      case n: Near => x - n.x <= 1 && n.x - x <= 1
      case _ => false
    }
  }

  def test(a: Near, b: Near, c: Near): Unit = {
    require(a == b && b == c)
    assert(a == c)
  }
}
