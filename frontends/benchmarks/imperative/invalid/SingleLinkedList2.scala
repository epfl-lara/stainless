import stainless.lang._

object SingleLinkedList2 {
  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  case class LinkedList(var head: Node) {
    def push_back(x: BigInt): Unit = {
      def iter(n: Cons): Unit = {
        n match {
          case Cons(_, Nil()) => { n.next = Cons(x, Nil()) }
          case Cons(_, rest: Cons) => iter(rest)
        }
      }

      head match {
        case Nil() => { head = Cons(x, Nil()) }
        case first: Cons => iter(first)
      }
    }

    def pop_front(): Option[BigInt] = {
      head match {
        case Nil() => None()
        case Cons(x, rest) => {
          head = rest
          Some(x)
        }
      }
    }

    def pop_back(): Option[BigInt] = {
      def iter(n: Cons): Option[BigInt] = {
        n match {
          case Cons(_, Cons(x, Nil())) => { n.next = Nil(); Some(x) }
          case Cons(_, rest: Cons) => iter(rest)
          case Cons(_, Nil()) => None()
        }
      }

      head match {
        case Nil() => None()
        case Cons(x, Nil()) => { head = Nil(); Some(x) }
        case first: Cons => iter(first)
      }
    }
  }

  def f: Unit = {
    val l = LinkedList(Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()
    val last = l.pop_back()

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](1))
  }
}
