import stainless.lang._

object QuotientDistinct {
  case class UPair(a: BigInt, b: BigInt) extends Quotient[UPair] {
    def eqv(that: UPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
  }

  def wrong(x: BigInt, y: BigInt): Unit = {
    assert(UPair(x, y) != UPair(y, x))
  }
}
