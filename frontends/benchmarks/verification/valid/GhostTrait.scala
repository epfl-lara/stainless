import stainless.lang._
import stainless.annotation._
import stainless.lang.StaticChecks._

// A ghost trait is erased: the classes that extend it stay plain classes, and get its methods
object GhostTrait {
  @ghost
  trait Bounded[A] {
    // Holds without a proof, unless the class overrides it
    @ghost
    def lemmaBounded(a: A, f: A => BigInt): {u: Unit with max(a, f) >= f(a)} = ()

    @ghost
    def lemmaPickIdempotent[B](a: A, b: B): {u: Unit with pick(pick(a, b)._1, b) == pick(a, b)} = ()

    // The class has to implement it, within this contract
    @ghost
    def bound(a: A, f: A => BigInt): BigInt = {
      require(f(a) >= 0)
      AbstractMethodBody[BigInt]()
    }.ensuring(res => res >= f(a))

    // The methods of the trait call each other
    @ghost
    def lemmaBoundPositive(a: A, f: A => BigInt): Unit = {
      require(f(a) >= 0)
      assert(bound(a, f) >= 0)
    }
  }

  def max[A](a: A, f: A => BigInt): BigInt = if (f(a) >= 0) f(a) else BigInt(0) - f(a)

  def pick[A, B](a: A, b: B): (A, B) = (a, b)

  case class Point(x: BigInt, y: BigInt) extends Bounded[Point] {
    @ghost
    override def bound(a: Point, f: Point => BigInt): BigInt = {
      require(f(a) >= 0)
      f(a) + 1
    }.ensuring(res => res > f(a))
  }

  class Interval(val lo: BigInt, val hi: BigInt) extends Bounded[BigInt] {
    // An override is the proof
    @ghost
    override def lemmaBounded(a: BigInt, f: BigInt => BigInt): {u: Unit with max(a, f) >= f(a)} = {
      assert(max(a, f) >= f(a))
    }

    // An override may ask for less than the trait
    @ghost
    override def bound(a: BigInt, f: BigInt => BigInt): BigInt = max(a, f)
  }

  // The class is still an algebraic data type: its values are compared structurally
  def structural(p: Point, q: Point): Unit = {
    require(p.x == q.x && p.y == q.y)
    assert(p == q)
  }

  // The methods are lemmas of the class
  @ghost
  def lemma(p: Point, i: Interval, f: Point => BigInt, g: BigInt => BigInt): Unit = {
    require(f(p) >= 0)
    p.lemmaBounded(p, f)
    assert(max(p, f) >= f(p))
    i.lemmaBounded(i.lo, g)
    assert(max(i.lo, g) >= g(i.lo))
    assert(p.bound(p, f) > f(p))
    p.lemmaBoundPositive(p, f)
  }
}
