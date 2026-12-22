import stainless.lang._

object QuotientConstructor {
  /** Sums, compared by their value, whose constructors take other sums. */
  sealed abstract class Sum extends Quotient[Sum] {
    def eqv(that: Sum): Boolean = value == that.value
    def eqvHash: Int = 0
    def value: BigInt = this match {
      case Num(n) => n
      case Add(l, r) => l.value + r.value
      case Shift(k, s) => k + s.value
    }
  }
  case class Num(n: BigInt) extends Sum
  case class Add(l: Sum, r: Sum) extends Sum
  case class Shift(k: BigInt, s: Sum) extends Sum {
    require(k >= 0)

    /** The proof of the law of the constructor. */
    def congruence_Shift(that: Shift): Unit = {
      assert(k + s.value == that.k + that.s.value)
    }
  }

  def commutes(x: Sum, y: Sum): Unit = {
    require(x == y)
    assert((Add(x, Num(1)): Sum) == (Add(y, Num(1)): Sum))
    assert((Shift(2, x): Sum) == (Shift(2, y): Sum))
  }

  def test(x: BigInt, y: BigInt): Unit = {
    assert((Add(Num(x), Num(y)): Sum) == (Add(Num(y), Num(x)): Sum))
  }
}
