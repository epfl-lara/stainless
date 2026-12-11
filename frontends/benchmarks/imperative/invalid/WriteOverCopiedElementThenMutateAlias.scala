import stainless.lang._

object WriteOverCopiedElementThenMutateAlias {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, j: Int, k: Int): Unit = {
    require(a.length == 2 && i == 0 && j == 0 && k == 1)

    a(i) = Box(1)
    a(k) = a(i)
    a(j) = Box(2)

    a(k).value = 3

    assert(a(i).value == 3)
  }
}
