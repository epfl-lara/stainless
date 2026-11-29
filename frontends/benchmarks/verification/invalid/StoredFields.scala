import stainless.lang._

object StoredFields {
  class C(var x: BigInt) {
    val snap: BigInt = x
  }

  // `snap` is the value of `x` when `c` was created
  def updated(c: C): Unit = {
    c.x += 1
    assert(c.snap == c.x)
  }
}
