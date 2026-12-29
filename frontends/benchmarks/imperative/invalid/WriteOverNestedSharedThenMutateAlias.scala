import stainless.lang._

object WriteOverNestedSharedThenMutateAlias {
  case class Box(var value: BigInt)
  case class Pair(var box: Box)

  def f(a: Array[Pair], i: Int, j: Int, k: Int): Unit = {
    require(a.length == 2 && i == 0 && j == 0 && k == 1)

    val b = Box(1)
    a(i) = Pair(b)
    a(k) = Pair(b)
    a(j) = Pair(Box(2))

    a(k).box.value = 3

    assert(a(i).box.value == 3)
  }
}
