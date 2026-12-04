import stainless.lang._

object RecursiveDetach {
  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  def detach(n: Cons, k: BigInt): Node = {
    decreases(if (k < 0) BigInt(0) else k)
    if (k <= 0) {
      val r = n.next
      n.next = Nil()
      r
    } else {
      detach(n, k - 1)
    }
  }

  def detachThenMutate(): Unit = {
    val n = Cons(1, Cons(2, Nil()))
    val r = detach(n, 0)
    r match {
      case c: Cons => c.value = 42
      case Nil() => ()
    }
    assert(n.next == Nil())
    assert(r == Cons(42, Nil()))
  }
}
