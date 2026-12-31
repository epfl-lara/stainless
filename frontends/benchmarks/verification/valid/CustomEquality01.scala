import stainless.lang._

// Two representations of the same rational number are equal
object CustomEquality01 {
  class Rational(val n: BigInt, val d: BigInt) extends EqualsLaws[Rational] {
    require(d > 0)

    override def equals(that: Any): Boolean = that match {
      case r: Rational => n * r.d == r.n * d
      case _ => false
    }
  }

  def test(): Unit = {
    assert(new Rational(1, 2) == new Rational(2, 4))
    assert(new Rational(1, 2) != new Rational(1, 3))
  }

  def doubled(r: Rational): Unit = {
    assert(new Rational(2 * r.n, 2 * r.d) == r)
  }
}
