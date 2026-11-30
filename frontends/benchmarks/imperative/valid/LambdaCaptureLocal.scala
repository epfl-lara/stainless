import stainless.lang._
import stainless.collection._

object LambdaCaptureLocal {
  case class Cell(var v: BigInt)

  def applyTwice(f: BigInt => BigInt, x: BigInt): BigInt = f(f(x))

  // Function values that capture mutable state, but don't outlive the function body
  def test(c: Cell, l: List[BigInt]): Unit = {
    require(c.v == 1)
    val f = (x: BigInt) => x + c.v
    assert(f(1) == 2)
    assert(applyTwice(f, 0) == 2)
    assert(applyTwice((x: BigInt) => x * c.v, 3) == 3)
    assert(((x: BigInt) => x - c.v)(1) == 0)
    assert(l.forall((x: BigInt) => x < c.v) == l.forall((x: BigInt) => x < 1))
  }
}
