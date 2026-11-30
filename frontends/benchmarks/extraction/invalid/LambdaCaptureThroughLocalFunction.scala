import stainless.lang._
object LambdaCaptureThroughLocalFunction {
  case class Cell(var v: BigInt)
  // The function value captures `c` through `g`
  def mk(c: Cell): Unit => BigInt = {
    def g(u: Unit): BigInt = c.v
    (u: Unit) => g(u)
  }
  def test(c: Cell): Unit = {
    c.v = 0
    val f = mk(c)
    c.v = 1
    assert(f(()) == 0) // false at runtime
  }
}
