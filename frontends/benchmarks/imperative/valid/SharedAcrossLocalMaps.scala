import stainless.lang._

object SharedAcrossLocalMaps {
  case class Box(var value: BigInt)

  def f(i: BigInt, k: BigInt): Unit = {
    require(k == i)

    val m = MutableMap.withDefaultValue[BigInt, Box](() => Box(0))
    val x = Box(1)
    m(i) = x
    val y = m(k)

    y.value = 5

    assert(x.value == 5)
  }
}
