import stainless.lang._

// Objects of mutable classes, whose fields read the immutable state of the outer instance, also through calls
object MemberObjectsMutableOuter {
  // The calls of `size` are followed into each override, as `Shape` is sealed
  sealed abstract class Shape {
    def size: BigInt
  }
  case class Square(side: BigInt) extends Shape {
    def size: BigInt = side * side
  }
  case class Point() extends Shape {
    def size: BigInt = 0
  }

  class C(var x: BigInt, val y: BigInt, val shape: Shape) {
    val twice: BigInt = 2 * y
    def squared: BigInt = y * y

    object O {
      val z: BigInt = y
      val w: BigInt = twice + z
      // Methods and functions that don't read mutable state
      val s: BigInt = squared
      val t: BigInt = increment(y)
      val u: BigInt = shape.size
      // Methods may read the mutable state, as Scala evaluates them at each call too
      def current: BigInt = x
    }
  }

  def increment(n: BigInt): BigInt = n + 1

  def test(c: C): Unit = {
    assert(c.O.s == c.y * c.y)
    assert(c.O.t == c.y + 1)
    assert(c.O.u == c.shape.size)
    assert(c.O.z == c.y)
    assert(c.O.w == 3 * c.y)
    c.x += 1
    assert(c.O.current == c.x)
    assert(c.O.z == c.y)
  }
}
