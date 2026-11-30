import stainless.lang._

object DoubleLinkedList2 {
  sealed abstract class Node
  case class Cons(var value: BigInt, var prev: Node, var next: Node) extends Node
  case class Nil() extends Node

  case class LinkedList(var head: Node, var last: Node) {
    def push_back(x: BigInt): Unit = {
      val node = Cons(x, last, Nil())

      last match {
        case end: Cons => { end.next = node }
        case Nil() => { head = node }
      }

      last = node
    }
  }

  def f: Unit = {
    val l = LinkedList(Nil(), Nil())
    l.push_back(1)
    l.push_back(2)

    assert(l.head.asInstanceOf[Cons].value == 1)
    assert(l.last.asInstanceOf[Cons].value == 1)
  }
}
