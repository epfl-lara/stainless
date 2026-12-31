import stainless.lang._

object QuotientBoundary {
  case class UP(a: BigInt, b: BigInt) extends Quotient[UP] {
    def eqv(that: UP): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def same(that: UP): Boolean = this == that
    def asSet: Set[UP] = Set(this)
  }

  def peek(p: UP): BigInt = p.a

  def test(p: UP): Boolean = p match {
    case UP(x, _) => x > 0
  }
}
