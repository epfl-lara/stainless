import stainless.lang._

// Two representations of the same rational number are equal
object CustomEquality01 {
  case class Rational(n: BigInt, d: BigInt) {
    require(d > 0)

    override def equals(that: Any): Boolean = that match {
      case r: Rational => n * r.d == r.n * d
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Rational(1, 2) == Rational(2, 4))
    assert(Rational(1, 2) != Rational(1, 3))
  }

  def doubled(r: Rational): Unit = {
    assert(Rational(2 * r.n, 2 * r.d) == r)
  }
}
