import stainless.lang._

object QuotientPrecondition {
  case class UPair(a: BigInt, b: BigInt) extends Quotient[UPair] {
    def eqv(that: UPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0

    /** Its precondition holds of `UPair(1, 2)`, but not of `UPair(2, 1)`, which is equivalent. */
    def other: BigInt = {
      require(a == 1)
      b
    }
  }
}
