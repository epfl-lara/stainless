import stainless.lang._

object MapCallWriteOverKnownKeyThenMutateAlias {
  case class Box(var value: BigInt)

  def put(m: MutableMap[Int, Box], i: Int, n: BigInt): Unit = {
    m(i) = Box(n)
  }

  def f(i: Int): Unit = {
    require(i == 1)
    val m = MutableMap.withDefaultValue[Int, Box](() => Box(0))
    m(1) = Box(1)
    val v = m(1)
    put(m, i, 5)
    v.value = 7
    assert(m(1).value == 7)
  }
}
