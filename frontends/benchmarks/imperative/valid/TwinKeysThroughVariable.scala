import stainless.lang._

object TwinKeysThroughVariable {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && 0 <= i && i < 3 && j == i)
    val v = a(i)
    a(j).value = 5
    assert(v.value == 5)
  }
}
