import stainless.lang._
import stainless.annotation._

// `==` means the user-defined `equals` in specifications and ghost code too
object CustomEquality08 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def untag(t: Tagged): Tagged = {
    Tagged(t.x, 0)
  }.ensuring(res => res == t)

  def keep(a: Tagged, b: Tagged): Tagged = {
    require(a == b)
    b
  }.ensuring(res => res == a)

  @ghost
  def lemma(t: Tagged): Unit = {
    assert(untag(t) == t)
  }
}
