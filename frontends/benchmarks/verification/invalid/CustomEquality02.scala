import stainless.lang._

// Structurally different values are equal for the user-defined `equals`
object CustomEquality02 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Tagged(1, 0) != Tagged(1, 5))
  }
}
