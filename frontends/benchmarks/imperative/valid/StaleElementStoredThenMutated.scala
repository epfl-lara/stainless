import stainless.lang._

object StaleElementStoredThenMutated {
  case class Box(var value: BigInt)
  case class Holder(var box: Box)

  def intoHolder(a: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && 0 <= i && i < 3 && j == i)
    a(i).value = 1
    a(j) = Box(7)
    val h = Holder(a(i))
    a(j).value = 5
    assert(h.box.value == 5)
  }

  def intoArray(a: Array[Box], b: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && b.length == 3 && 0 <= i && i < 3 && j == i)
    a(i).value = 1
    a(j) = Box(7)
    b(0) = a(i)
    a(j).value = 5
    assert(b(0).value == 5)
  }
}
