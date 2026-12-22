import stainless.lang._

object QuotientInvariant {
  sealed abstract class Sum extends Quotient[Sum] {
    def eqv(that: Sum): Boolean = value == that.value
    def eqvHash: Int = 0
    def value: BigInt = this match {
      case Add(a, b) => a + b
      case Wrap(s) => s.value
    }
  }
  case class Add(a: BigInt, b: BigInt) extends Sum
  /** Its invariant holds of `Wrap(Add(1, 2))`, but not of `Wrap(Add(2, 1))`, although the two sums are equivalent. */
  case class Wrap(s: Sum) extends Sum {
    require(s match {
      case Add(a, b) => a <= b
      case Wrap(_) => true
    })
  }
}
