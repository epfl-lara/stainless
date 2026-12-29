import stainless.lang._

object LocalFunctionMutatesCapturedElement {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int): Unit = {
    require(a.length == 3 && i == 1)
    val v = a(1)
    def bump(): Unit = {
      require(a.length == 3 && 0 <= i && i < 3)
      a(i).value = 5
    }
    bump()
    assert(v.value == 5)
  }
}
