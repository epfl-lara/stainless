import stainless.lang._

// The user-defined `equals` tells these two values apart
object CustomEquality01 {
  case class Tagged(x: Int, tag: Int) {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Tagged(1, 0) == Tagged(2, 0))
  }
}
