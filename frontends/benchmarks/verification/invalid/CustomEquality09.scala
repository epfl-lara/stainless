import stainless.lang._

// The user-defined `equals` of a mutable class reads its current state
object CustomEquality09 {
  class Counter(var count: Int, val name: Int) extends EqualsLaws[Counter] {
    override def equals(that: Any): Boolean = that match {
      case c: Counter => count == c.count
      case _ => false
    }
  }

  def test(): Unit = {
    val a = new Counter(0, 1)
    val b = new Counter(0, 2)
    assert(a == b)
    a.count = 1
    assert(a == b)
  }
}
