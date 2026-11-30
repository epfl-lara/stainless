import stainless.lang._

object LambdaCaptureReturned {
  case class Cell(var v: BigInt)

  // The function value outlives `mk`, and `c` may be mutated in the meantime
  def mk(c: Cell): Unit => BigInt = (u: Unit) => c.v

  def test(c: Cell): Unit = {
    c.v = 0
    val f = mk(c)
    c.v = 1
    assert(f(()) == 0) // false at runtime
  }
}
