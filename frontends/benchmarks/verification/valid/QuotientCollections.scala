import stainless.lang._
import stainless.collection._

object QuotientCollections {
  case class GPair[T](a: T, b: T) extends Quotient[GPair[T]] {
    def eqv(that: GPair[T]): Boolean =
      (a == that.a && b == that.b) || (a == that.b && b == that.a)
    def eqvHash: Int = 0
    def has(x: T): Boolean = a == x || b == x
    def flip: GPair[T] = GPair(b, a)
  }

  /** Finite sets of integers, represented by lists. */
  case class LSet(l: List[BigInt]) extends Quotient[LSet] {
    def eqv(that: LSet): Boolean = l.content == that.l.content
    def eqvHash: Int = 0
    def contains(x: BigInt): Boolean = l.contains(x)
    def add(x: BigInt): LSet = LSet(x :: l)
    def union(that: LSet): LSet = LSet(l ++ that.l)
  }

  object LSet {
    def empty: LSet = LSet(Nil())
    def single(x: BigInt): LSet = LSet(List(x))
  }

  case class Edge(p: GPair[BigInt], w: BigInt)

  def flipSame[T](p: GPair[T]): Unit = {
    assert(p.flip == p)
  }

  def nested(x: BigInt, y: BigInt): Unit = {
    assert(Edge(GPair(x, y), 1) == Edge(GPair(y, x), 1))
    val o: Option[GPair[BigInt]] = Some(GPair(x, y))
    assert(o == Some(GPair(y, x)))
    assert(Edge(GPair(x, y), 1).p.has(x))
  }

  def sets(x: BigInt, y: BigInt): Unit = {
    assert(LSet.empty.add(x).add(y) == LSet.empty.add(y).add(x))
    assert(LSet.single(x).add(x) == LSet.single(x))
    assert(LSet.single(x).union(LSet.single(y)).contains(y))
  }

  def mapKeys(x: BigInt, y: BigInt): Unit = {
    val m = Map[LSet, BigInt](LSet.empty.add(x).add(y) -> BigInt(1))
    assert(m(LSet.empty.add(y).add(x)) == 1)
  }
}
