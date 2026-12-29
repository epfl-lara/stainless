import stainless.lang._

object CallWriteOverKnownFieldElementThenMutateAlias {
  case class Box(var value: BigInt)
  case class Cell(var arr: Array[Box])

  def put(c: Cell, i: Int, n: BigInt): Unit = {
    require(0 <= i && i < c.arr.length)
    c.arr(i) = Box(n)
  }

  def f(c: Cell, i: Int): Unit = {
    require(c.arr.length == 3 && i == 1)
    val v = c.arr(1)
    put(c, i, 5)
    v.value = 7
    assert(c.arr(1).value == 7)
  }
}
