import stainless.lang._

object MapWriteOverSharedKeyThenMutateAlias {
  case class Box(var value: BigInt)

  def f(m: MutableMap[BigInt, Box], i: BigInt, j: BigInt, k: BigInt): Unit = {
    require(i == 0 && j == 0 && k == 1)

    val b = Box(1)
    m(i) = b
    m(k) = b
    m(j) = Box(2)

    m(k).value = 3

    assert(m(i).value == 3)
  }
}
