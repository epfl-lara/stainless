import stainless.lang._

object UnionReadWrong {
  case class Cell(var v: BigInt)
  sealed abstract class L
  case class N() extends L
  case class C(c: Cell, next: L) extends L

  def make(b: Boolean): L =
    if (b) C(Cell(0), N()) else C(Cell(0), C(Cell(0), N()))

  def main(b: Boolean): Unit = {
    val l = make(b)
    l match {
      case C(_, C(d, _)) => d.v = 1
      case _ => ()
    }
    assert(b || l == C(Cell(0), C(Cell(0), N())))
  }
}
