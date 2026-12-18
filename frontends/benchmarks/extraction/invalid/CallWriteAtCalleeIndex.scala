import stainless.lang._

object CallWriteAtCalleeIndex {
  case class Box(var value: BigInt)

  def putNext(arr: Array[Box], i: Int, n: BigInt): Unit = {
    require(0 <= i && i < arr.length - 1)
    val k = i + 1
    arr(k) = Box(n)
  }

  def f(a: Array[Box], i: Int): Unit = {
    require(a.length == 3 && i == 0)
    val v = a(1)
    putNext(a, i, 5)
    v.value = 7
  }
}
