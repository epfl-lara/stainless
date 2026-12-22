import stainless.lang._

object QuotientLawName {
  case class UPair(a: BigInt, b: BigInt) extends Quotient[UPair] {
    def eqv(that: UPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0

    /** It is named as a law but proves none, as there is no method `first`: it must respect `eqv` itself. */
    def congruence_first: BigInt = a
  }

  def test(x: BigInt, y: BigInt): Unit = {
    require(x < y)
    assert(UPair(x, y).congruence_first == UPair(y, x).congruence_first) // false at runtime
  }
}
