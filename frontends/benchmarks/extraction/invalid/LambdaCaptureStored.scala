import stainless.lang._

object LambdaCaptureStored {
  case class Cell(var v: BigInt)
  case class Wrapper(f: Unit => BigInt)

  // The function value is stored in the result, and outlives `wrap`
  def wrap(c: Cell): Wrapper = Wrapper((u: Unit) => c.v)

  def test(c: Cell): Unit = {
    c.v = 0
    val w = wrap(c)
    c.v = 1
    assert(w.f(()) == 0) // false at runtime
  }
}
