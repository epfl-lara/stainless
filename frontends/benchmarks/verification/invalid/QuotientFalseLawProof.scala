import stainless.lang._

object QuotientFalseLawProof {
  case class UP(a: BigInt, b: BigInt) extends Quotient[UP] {
    def eqv(that: UP): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0

    /** An override of a law must return `true`. */
    override def eqvSymmetric(that: UP): Boolean = false
  }
}
