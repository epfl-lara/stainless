import stainless.lang._

// `==` on a plain class calls its user-defined `equals`
object CustomEquality04 {
  class Point(val x: Int, val y: Int, val label: Int) extends EqualsLaws[Point] {
    override def equals(that: Any): Boolean = that match {
      case p: Point => x == p.x && y == p.y
      case _ => false
    }
  }

  def test(): Unit = {
    val p = new Point(1, 2, 0)
    val q = new Point(1, 2, 7)
    val r = new Point(1, 3, 0)
    assert(p == q)
    assert(p != r)
  }
}
