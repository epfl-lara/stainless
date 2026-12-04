import stainless.lang._

object CallerAlias {
  case class Cell(var x: BigInt)
  case class Box(var f: Cell)

  def g(p: Box, c: Boolean): Unit = {
    if (c) p.f = Cell(0)
  }

  def main(c: Boolean): Unit = {
    val p = Box(Cell(1))
    val y = p.f
    g(p, c)
    y.x = 42
    assert(c || p.f.x == 42)
  }
}
