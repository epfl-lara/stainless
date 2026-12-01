import stainless.lang._
object LocalFunctionEscapingCapture {
  case class A(var m: BigInt)
  def t(a: A): Unit = {
    def mk(): BigInt => BigInt = x => a.m
    val g = mk()
    val m0 = a.m
    a.m = a.m + 1
    assert(g(0) == m0) // false in Scala
  }
}
