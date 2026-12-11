import stainless.lang._

object LoopMutatesElementsAtCounter {
  case class Box(var value: BigInt)
  case class Holder(var box: Box)

  def f(a: Array[Box]): Unit = {
    require(a.length == 3)
    var w = 0
    (while (w < 2) {
      decreases(2 - w)
      a(w).value = 38
      a(2) = Box(42)
      w += 1
    }).invariant(0 <= w && w <= 2 && a.length == 3)
    val h = Holder(a(0))
    h.box.value = 9
    assert(a(0).value == 9)
    assert(a(2).value == 42)
  }
}
