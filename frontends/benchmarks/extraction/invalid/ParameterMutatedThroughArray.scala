import stainless.lang._

object ParameterMutatedThroughArray {
  case class Box(var value: BigInt)

  def f(a: Array[Box], b: Box, i: Int): Unit = {
    require(a.length == 3 && 0 <= i && i < 3)
    a(i) = b
    a(i).value = 5
  }
}
