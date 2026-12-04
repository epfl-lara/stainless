import stainless.lang._

object AmbiguousHolder {
  case class Box(var value: BigInt)
  case class Holder(var box: Box)

  def pick(x: BigInt): Boolean = x > 0

  def f(x: BigInt): Unit = {
    val c1 = Box(1)
    val c2 = Box(2)
    val h = {
      val t = pick(x)
      Holder(if (t) c1 else c2)
    }
    c1.value = 5
    assert(h.box.value == 5 || h.box.value == 2)
  }
}
