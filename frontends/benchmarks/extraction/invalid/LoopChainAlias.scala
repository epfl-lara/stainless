import stainless.lang._

object LoopChainAlias {
  case class Box(var value: BigInt)

  sealed abstract class Chain
  case class Link(box: Box, next: Chain) extends Chain
  case class End() extends Chain

  def f: Unit = {
    val b = Box(1)
    var c: Chain = End()
    var i = 0
    while (i < 3) {
      c = Link(b, c)
      i += 1
    }
    b.value = 5
    c match {
      case Link(box, _) => assert(box.value == 5)
      case End() => ()
    }
  }
}
