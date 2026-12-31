import stainless.lang._

object QuotientObservesRepresentation {
  case class OPair(a: BigInt, b: BigInt) extends Quotient[OPair] {
    def eqv(that: OPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    /** Distinguishes equivalent pairs: its congruence law is invalid. */
    def first: BigInt = a
  }

  def wrong(x: BigInt, y: BigInt): Unit = {
    require(x != y)
    assert(OPair(x, y).first == OPair(y, x).first)
  }
}
