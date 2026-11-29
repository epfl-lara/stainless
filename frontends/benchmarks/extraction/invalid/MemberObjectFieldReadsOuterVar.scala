import stainless.lang._

object MemberObjectFieldReadsOuterVar {
  // Scala initialises `O` once, at its first access, so `snap` is not `x` after `x` is updated
  class C(var x: BigInt) {
    object O {
      val snap: BigInt = x
    }
  }

  def test(c: C): Unit = {
    c.O.snap
    c.x += 1
    assert(c.O.snap == c.x)
  }
}
