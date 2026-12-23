import stainless.lang._

object QuotientCopy {
  case class UP(a: BigInt, b: BigInt) extends Quotient[UP] {
    def eqv(that: UP): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def shifted: UP = copy(a = a + 1, b = b + 1)
  }

  /** Its result depends on the order of the pair. */
  def reset(p: UP): UP = p.copy(a = 0)
}
