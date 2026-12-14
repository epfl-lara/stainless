import stainless.lang._

// Only `==` changes: pattern matching and field accesses still see the whole value,
// and types without a custom equality keep the structural one
object CustomEquality11 {
  case class Tagged(x: Int, tag: Int) {
    override def equals(that: Any): Boolean = that match {
      case t: Tagged => x == t.x
      case _ => false
    }
  }

  case class Plain(x: Int, tag: Int)

  def test(): Unit = {
    val a = Tagged(1, 0)
    val b = Tagged(1, 5)
    assert(a == b)
    assert(a.tag != b.tag)
    b match {
      case Tagged(x, tag) => assert(x == 1 && tag == 5)
    }
    assert(Plain(1, 0) != Plain(1, 5))
    assert(Plain(1, 0) == Plain(1, 0))
    assert(Some(Plain(1, 0)) == Some(Plain(1, 0)))
  }

  def branch(a: Tagged, b: Tagged): Int = {
    if (a == b) a.x - b.x else 0
  }.ensuring(_ == 0)
}
