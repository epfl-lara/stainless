import stainless.lang._

object LambdaCapturePassedToMutatingCall {
  case class Cell(var v: BigInt)

  def update(c: Cell, f: Unit => BigInt): BigInt = {
    c.v = 1
    f(())
  }

  def test(c: Cell): Unit = {
    c.v = 0
    // `update` mutates `c` before applying the function value
    val res = update(c, (u: Unit) => c.v)
    assert(res == 0) // false at runtime
  }
}
