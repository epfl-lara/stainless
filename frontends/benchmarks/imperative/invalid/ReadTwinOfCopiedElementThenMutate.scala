import stainless.lang._

object ReadTwinOfCopiedElementThenMutate {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int): Unit = {
    require(a.length == 3 && i == 0 && a(0).value == 0 && a(1).value == 1)
    a(0) = a(1)
    a(0) = a(i)
    a(i).value = 45
    assert(a(1).value != 45)
  }
}
