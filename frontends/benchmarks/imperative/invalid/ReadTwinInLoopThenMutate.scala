import stainless.lang._

object ReadTwinInLoopThenMutate {
  case class Box(var value: BigInt)

  def f(a: Array[Box]): Unit = {
    require(a.length == 3 && a(1).value == 1)
    a(0) = a(1)
    var k = 0
    (while (k < 1) {
      decreases(1 - k)
      a(k).value = 9
      assert(a(1).value != 9)
      k += 1
    }).invariant(0 <= k && k <= 1 && a.length == 3)
  }
}
