import stainless.lang._

object QuotientLawResult {
  case class UP(a: BigInt, b: BigInt) extends Quotient[UP] {
    def eqv(that: UP): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def sum: BigInt = a + b

    /** A proof must not return a value that depends on the order of the pair. */
    def congruence_sum(that: UP): BigInt = a
  }
}
