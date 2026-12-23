import stainless.lang._

object QuotientHierarchy {
  /** Shapes, compared by perimeter (linear, for every solver). */
  sealed abstract class Shape extends Quotient[Shape] {
    def eqv(that: Shape): Boolean = perimeter == that.perimeter
    def eqvHash: Int = 0
    def perimeter: BigInt = this match {
      case Sq(s) => 4 * s
      case Rect(a, b) => 2 * (a + b)
    }
  }
  case class Sq(s: BigInt) extends Shape
  case class Rect(a: BigInt, b: BigInt) extends Shape

  def same(x: BigInt, y: BigInt): Unit = {
    assert(Sq(2) == Rect(1, 3))
    assert((Rect(x, y): Shape) == (Rect(y, x): Shape))
  }
}
