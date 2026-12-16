import stainless.lang._

object QuotientLawSignature {
  case class UP(a: BigInt, b: BigInt) extends Quotient[UP] {
    def eqv(that: UP): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0

    /** The proof of the symmetry of `eqv` must take a `UP`. */
    def eqvSymmetric(b: BigInt): Unit = ()
  }
}
