import stainless.lang._

object WriteAtReadIndexThenMutateAlias {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, j: Int, k: Int): Unit = {
    require(a.length == 2 && i == 0 && j == 0 && k == 1)

    val b = Box(1)
    a(i) = b
    a(k) = b
    val old = a(j).value
    a(j) = Box(2)

    a(k).value = 3

    assert(a(i).value == 3)
  }
}
