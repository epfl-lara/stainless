import stainless.lang._

object ReadTwinAfterBranchCopyThenMutate {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int, k: Int, c: Boolean): Unit = {
    require(a.length == 3 && i == 2 && k == 0 && c && a(2).value == 2)
    val b = a(i)
    if (c) { a(k) = Box(20) } else { a(1) = b }
    a(2).value = 40
    assert(b.value != 40)
  }
}
