import stainless.lang._

object HolderArrayElementSharedWithArray {
  case class Box(var value: BigInt)
  case class Holder(var box: Box)

  def f(a: Array[Box], hs: Array[Holder], i: Int, j: Int): Unit = {
    require(a.length == 3 && hs.length == 3 && 0 <= i && i < 3 && 0 <= j && j < 3)
    hs(j).box = a(i)
    hs(j).box.value = 7
    assert(a(i).value == 7)
    a(i).value = 8
    assert(hs(j).box.value == 8)
  }
}
