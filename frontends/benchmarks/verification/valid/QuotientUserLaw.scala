import stainless.lang._
import stainless.collection._

object QuotientUserLaw {
  def countOf(l: List[BigInt], x: BigInt): BigInt = l match {
    case Nil() => BigInt(0)
    case Cons(h, t) => (if (h == x) BigInt(1) else BigInt(0)) + countOf(t, x)
  }

  /** Multisets as lists, compared by counts, whose laws the user proves. */
  case class MSet(l: List[BigInt]) extends Quotient[MSet] {
    def eqv(that: MSet): Boolean = forall((x: BigInt) => countOf(l, x) == countOf(that.l, x))
    def eqvHash: Int = 0
    def count(x: BigInt): BigInt = countOf(l, x)

    /** A proof with the precondition of the law. */
    def congruence_count(that: MSet, x: BigInt): Unit = {
      require(eqv(that))
    }.ensuring(_ => count(x) == that.count(x))

    /** A proof of the transitivity law, which overrides its default. */
    override def eqvTransitive(b: MSet, c: MSet): Boolean = {
      assert(!eqv(b) || !b.eqv(c) || count(0) == c.count(0))
      super.eqvTransitive(b, c)
    }
  }

  def client(a: MSet, b: MSet, x: BigInt): Unit = {
    require(a == b)
    assert(a.count(x) == b.count(x))
  }
}
