import stainless.lang._

// The user-defined `equals` tells these two values apart
object CustomEquality01 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Tagged(1, 0) == Tagged(2, 0))
  }
}
