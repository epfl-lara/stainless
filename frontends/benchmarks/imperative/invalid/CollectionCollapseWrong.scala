import stainless.lang._

object CollectionCollapseWrong {
  case class Cell(var x: BigInt)
  case class Box(var a: Array[Cell])

  def g(p: Box, c: Boolean, n: BigInt): Unit = {
    require(p.a.length == 2)
    val b = c && n > 0
    if (b) p.a = Array(Cell(0), Cell(0))
  }.ensuring(_ => p.a.length == 2)

  def main(c: Boolean, n: BigInt): Unit = {
    val p = Box(Array(Cell(1), Cell(2)))
    g(p, c, n)
    val z = p.a(0)
    z.x = 42
    assert(p.a(1).x == 42)
  }
}
