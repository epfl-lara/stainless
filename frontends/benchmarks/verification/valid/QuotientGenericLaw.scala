import stainless.lang._

object QuotientGenericLaw {
  /** Two lists of the same length are equivalent. */
  sealed abstract class Count[A] extends Quotient[Count[A]] {
    def eqv(that: Count[A]): Boolean = size == that.size
    def eqvHash: Int = 0

    def size: BigInt = this match {
      case Zero() => 0
      case Succ(_, tail) => tail.size + 1
    }

    def replicate[B](f: BigInt => B): B = f(size)

    /** The proof has the type parameter of the member, and a parameter of a type that depends on it. */
    def congruence_replicate[B](that: Count[A], f: BigInt => B): Unit = {
      assert(size == that.size)
    }
  }
  case class Zero[A]() extends Count[A]
  case class Succ[A](head: A, tail: Count[A]) extends Count[A]

  def test(a: Count[Int], b: Count[Int]): Unit = {
    require(a.size == b.size)
    assert(a == b)
    assert(a.replicate(n => n > 2) == b.replicate(n => n > 2))
  }
}
