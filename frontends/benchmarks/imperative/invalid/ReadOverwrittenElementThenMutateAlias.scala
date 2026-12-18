import stainless.lang._

object ReadOverwrittenElementThenMutateAlias {
  case class Box(var value: BigInt)

  def f(i: Int, j: Int): Unit = {
    require(i == 0 && j == 0)

    val a = Array(Box(0), Box(0))
    a(i) = Box(1)
    a(j) = Box(2)
    val c = a(i)

    a(j).value = 3

    assert(c.value == 2)
  }
}
