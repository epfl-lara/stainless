import stainless.lang._
import stainless.annotation._
import stainless.lang.StaticChecks._

// A trait that only has laws is erased: the classes that extend it stay plain classes, and state its laws
object LawTrait {
  @lawTrait
  trait Bounded[A] {
    @law
    def lawBounded(a: A, f: A => BigInt): Boolean = max(a, f) >= f(a)

    @law
    def lawMaxIdempotent[B](a: A, b: B): Boolean = pick(pick(a, b)._1, b) == pick(a, b)
  }

  def max[A](a: A, f: A => BigInt): BigInt = if (f(a) >= 0) f(a) else BigInt(0) - f(a)

  def pick[A, B](a: A, b: B): (A, B) = (a, b)

  // The laws hold without a proof
  case class Point(x: BigInt, y: BigInt) extends Bounded[Point]

  // An override is the proof of the law, and `super` is its statement
  class Interval(val lo: BigInt, val hi: BigInt) extends Bounded[BigInt] {
    override def lawBounded(a: BigInt, f: BigInt => BigInt): Boolean = {
      assert(max(a, f) >= f(a))
      super.lawBounded(a, f)
    }
  }

  // The class is still an algebraic data type: its values are compared structurally
  def structural(p: Point, q: Point): Unit = {
    require(p.x == q.x && p.y == q.y)
    assert(p == q)
  }

  // A law is a lemma of the class
  def lemma(p: Point, i: Interval, f: Point => BigInt, g: BigInt => BigInt): Unit = {
    assert(p.lawBounded(p, f))
    assert(max(p, f) >= f(p))
    assert(i.lawBounded(i.lo, g))
    assert(max(i.lo, g) >= g(i.lo))
  }
}
