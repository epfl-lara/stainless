import stainless.lang._

object QuotientWeakLaw {
  case class OPair(a: BigInt, b: BigInt) extends Quotient[OPair] {
    def eqv(that: OPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def first: BigInt = a

    /** Its precondition doesn't follow from the law's, which it would weaken. */
    def congruence_first(that: OPair): Unit = {
      require(a == that.a)
    }
  }
}
