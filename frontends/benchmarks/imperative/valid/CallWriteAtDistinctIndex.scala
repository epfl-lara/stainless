import stainless.lang._

object CallWriteAtDistinctIndex {
  case class Box(var value: BigInt)

  def put(arr: Array[Box], i: Int, n: BigInt): Unit = {
    require(0 <= i && i < arr.length)
    arr(i) = Box(n)
  }

  def f(a: Array[Box], i: Int): Unit = {
    require(a.length == 3 && a(1).value == 1 && i == 2)
    val v = a(1)
    put(a, i, 5)
    v.value = 7
    assert(a(1).value == 7 && a(2).value == 5)
  }
}
