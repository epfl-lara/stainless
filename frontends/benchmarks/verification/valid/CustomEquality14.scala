import stainless.lang._

// A user-defined `equals` that compares a field with its own user-defined `equals`
object CustomEquality14 {
  class Tagged(val x: Int, val tag: Int) extends EqualsLaws[Tagged] {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  class Wallet(val owner: Tagged, val amount: Int, val note: Int) extends EqualsLaws[Wallet] {
    override def equals(that: Any): Boolean = that match {
      case w: Wallet => owner == w.owner && amount == w.amount
      case _ => false
    }
  }

  def test(): Unit = {
    val a = new Wallet(Tagged(1, 0), 10, 0)
    val b = new Wallet(Tagged(1, 5), 10, 7)
    val c = new Wallet(Tagged(2, 0), 10, 0)
    val d = new Wallet(Tagged(1, 0), 11, 0)
    assert(a == b)
    assert(a != c)
    assert(a != d)
  }
}
