import stainless.lang._

// A user-defined `equals` need not be symmetric
object CustomEquality06 {
  case class Ordered(x: Int) {
    override def equals(that: Any): Boolean = that match {
      case o: Ordered => x <= o.x
      case _ => false
    }
  }

  def test(a: Ordered, b: Ordered): Unit = {
    require(a == b)
    assert(b == a)
  }
}
