import stainless.lang._

object CallSwapOverKnownElement {
  case class Box(var value: BigInt)

  def swap(arr: Array[Box], i: Int, j: Int): Unit = {
    require(0 <= i && i < arr.length && 0 <= j && j < arr.length)
    val t = arr(i)
    arr(i) = arr(j)
    arr(j) = t
  }

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && a(0).value == 0 && a(1).value == 1 && i == 1 && j == 0)
    val v = a(1)
    swap(a, i, j)
    assert(v.value == 0)
  }
}
