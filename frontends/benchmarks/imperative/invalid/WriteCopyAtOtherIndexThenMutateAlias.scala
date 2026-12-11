import stainless.lang._

object WriteCopyAtOtherIndexThenMutateAlias {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, m: Int, j: Int): Unit = {
    require(a.length == 3 && i == 0 && m == 2 && j == 2)

    a(i) = Box(1)
    a(m) = Box(7)
    a(j) = a(i)

    a(m).value = 3

    assert(a(i).value == 1)
  }
}
