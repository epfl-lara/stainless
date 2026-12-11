import stainless.lang._

object LocalFunctionWriteOverCapturedElement {
  case class Box(var value: BigInt)

  def f(a: Array[Box], i: Int): Unit = {
    require(a.length == 3 && 0 <= i && i < 3)
    val v = a(1)
    def put(): Unit = {
      require(a.length == 3 && 0 <= i && i < 3)
      a(i) = Box(5)
    }
    put()
    v.value = 7
  }
}
