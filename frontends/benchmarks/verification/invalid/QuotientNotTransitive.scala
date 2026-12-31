import stainless.lang._

object QuotientNotTransitive {
  /** `eqv` is not transitive, so it is not an equivalence. */
  case class Near(x: BigInt) extends Quotient[Near] {
    def eqv(that: Near): Boolean = x - that.x <= 1 && that.x - x <= 1
    def eqvHash: Int = 0
  }

  def chain(): Unit = {
    assert(Near(0) == Near(2))
  }
}
