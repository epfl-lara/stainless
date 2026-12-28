import stainless.lang._

// A user-defined `equals` need not be reflexive: `==` must not be taken for mathematical equality
object CustomEquality03 {
  class Never(val x: Int) extends EqualsLaws[Never] {
    override def equals(that: Any): Boolean = false
  }

  def test(n: Never): Unit = {
    assert(n == n)
  }
}
