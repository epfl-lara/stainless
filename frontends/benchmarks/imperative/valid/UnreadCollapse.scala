import stainless.lang._

object UnreadCollapse {
  case class Cell(var x: BigInt)
  case class Box(var f: Cell)

  def g(p: Box, c: Boolean, n: BigInt): Unit = {
    val b = c && n > 0
    if (b) p.f = Cell(0)
  }

  def main(c: Boolean, n: BigInt): Unit = {
    val p = Box(Cell(1))
    g(p, c, n)
    p.f.x = 42
    assert(p.f.x == 42)
  }
}
