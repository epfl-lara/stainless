import stainless.lang._

object RecursiveLast {
  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  def last(n: Cons): Cons = {
    decreases(n)
    n.next match {
      case Nil() => n
      case c: Cons => last(c)
    }
  }

  def lastThenMutate(): Unit = {
    val l = Cons(1, Cons(2, Nil()))
    last(l).value = 42
    assert(l.next == Cons(42, Nil()))
  }
}
