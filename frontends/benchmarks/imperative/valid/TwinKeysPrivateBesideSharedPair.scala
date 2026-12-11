import stainless.lang._

object TwinKeysPrivateBesideSharedPair {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, j: Int): Unit = {
    require(a.length == 3 && i == 0 && j == 0)
    a(2) = a(1)
    a(i).value = 43
    a(j).value = 25
    assert(a(i).value == 25)
    assert(a(2).value == a(1).value)
  }
}
