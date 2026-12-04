import stainless.lang._

object DoubleLinkedList3 {
  sealed abstract class Node
  case class Cons(var value: BigInt, var prev: Node, var next: Node) extends Node
  case class Nil() extends Node

  case class LinkedList(var head: Node, var last: Node)

  def push_back(l: LinkedList, x: BigInt): Unit = {
    val node = Cons(x, l.last, Nil())

    l.last match {
      case end: Cons => { end.next = node }
      case Nil() => { l.head = node }
    }

    l.last = node
  }

  def f: Unit = {
    val l = LinkedList(Nil(), Nil())
    push_back(l, 1)
    push_back(l, 2)

    assert(l.head.asInstanceOf[Cons].value == 1)
    assert(l.last.asInstanceOf[Cons].value == 2)
  }
}
