import stainless.lang._

object SharedAcrossFieldArrays {
  case class Box(var value: BigInt)
  case class Holder(arr: Array[Box])

  def f(i: Int, k: Int, j: Int): Unit = {
    require(0 <= i && i < 2 && k == i && 0 <= j && j < 2)

    val o = Holder(Array(Box(0), Box(0)))
    val c = Array(Box(0), Box(0))
    val x = Box(1)
    o.arr(i) = x
    c(j) = x
    val y = o.arr(k)

    y.value = 5

    assert(x.value == 5)
    assert(c(j).value == 5)
  }
}
