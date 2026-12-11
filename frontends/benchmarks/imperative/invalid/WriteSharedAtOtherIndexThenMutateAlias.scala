import stainless.lang._

object WriteSharedAtOtherIndexThenMutateAlias {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, k: Int, m: Int, j: Int): Unit = {
    require(a.length == 3 && i == 0 && k == 1 && m == 2 && j == 2)

    val b = Box(1)
    a(i) = b
    a(k) = b
    a(m) = Box(7)
    a(j) = b

    a(m).value = 3

    assert(a(i).value == 1)
  }
}
