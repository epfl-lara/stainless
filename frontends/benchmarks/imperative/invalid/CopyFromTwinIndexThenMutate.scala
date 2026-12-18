import stainless.lang._

object CopyFromTwinIndexThenMutate {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && 0 <= i && i < 2 && j == i)
    a(j).value = 7
    a(2) = a(i)
    a(j).value = 5
    assert(a(2).value != 5)
  }
}
