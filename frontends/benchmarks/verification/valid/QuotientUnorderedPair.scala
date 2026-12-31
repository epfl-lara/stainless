import stainless.lang._

object QuotientUnorderedPair {
  /** Unordered pairs: `==` compares the pairs with `eqv`. */
  case class UPair(a: BigInt, b: BigInt) extends Quotient[UPair] {
    def eqv(that: UPair): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def sum: BigInt = a + b
    def max: BigInt = if (a >= b) a else b
    def contains(x: BigInt): Boolean = a == x || b == x
  }

  def swap(x: BigInt, y: BigInt): Unit = {
    assert(UPair(x, y) == UPair(y, x))
  }

  def sums(p: UPair, q: UPair): Unit = {
    require(p == q)
    assert(p.sum == q.sum)
  }

  def setOnce(x: BigInt, y: BigInt): Unit = {
    val s = Set(UPair(x, y), UPair(y, x))
    assert(s.contains(UPair(y, x)))
    assert(s == Set(UPair(x, y)))
  }

  def generic[T](a: T, b: T): Boolean = a == b

  def genericAtQuotient(x: BigInt, y: BigInt): Unit = {
    assert(generic(UPair(x, y), UPair(y, x)))
  }
}
