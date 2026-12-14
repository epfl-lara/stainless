import stainless.lang._

// This `equals` is an equivalence relation, and it can be proved through `==`
object CustomEquality12 {
  case class Tagged(x: Int, tag: Int) {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  def reflexive(a: Tagged): Unit = {
    assert(a == a)
  }

  def symmetric(a: Tagged, b: Tagged): Unit = {
    require(a == b)
    assert(b == a)
  }

  def transitive(a: Tagged, b: Tagged, c: Tagged): Unit = {
    require(a == b && b == c)
    assert(a == c)
  }

  def negation(a: Tagged, b: Tagged): Unit = {
    assert((a != b) == !(a == b))
    assert((a != b) == !a.equals(b))
  }
}
