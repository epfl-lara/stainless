import stainless.lang._

// Objects of mutable classes, whose fields read the immutable state of the outer instance, also through calls
object MemberObjectsMutableOuter {
  class C(var x: BigInt, val y: BigInt) {
    val twice: BigInt = 2 * y
    def squared: BigInt = y * y

    object O {
      val z: BigInt = y
      val w: BigInt = twice + z
      // Methods and functions that don't read mutable state
      val s: BigInt = squared
      val t: BigInt = increment(y)
      // Methods may read the mutable state, as Scala evaluates them at each call too
      def current: BigInt = x
    }
  }

  def increment(n: BigInt): BigInt = n + 1

  def test(c: C): Unit = {
    assert(c.O.s == c.y * c.y)
    assert(c.O.t == c.y + 1)
    assert(c.O.z == c.y)
    assert(c.O.w == 3 * c.y)
    c.x += 1
    assert(c.O.current == c.x)
    assert(c.O.z == c.y)
  }
}
