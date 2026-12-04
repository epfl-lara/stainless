import stainless.lang._

object SingleLinkedList1Generic {
  sealed abstract class Node[T]
  case class Cons[T](var value: T, var next: Node[T]) extends Node[T]
  case class Nil[T]() extends Node[T]

  case class LinkedList[T](var head: Node[T]) {
    def push_back(x: T): Unit = {
      def iter(n: Cons[T]): Unit = {
        n match {
          case Cons(_, Nil()) => { n.next = Cons(x, Nil()) }
          case Cons(_, rest: Cons[T]) => iter(rest)
        }
      }

      head match {
        case Nil() => { head = Cons(x, Nil()) }
        case first: Cons[T] => iter(first)
      }
    }

    def pop_front(): Option[T] = {
      head match {
        case Nil() => None()
        case Cons(x, rest) => {
          head = rest
          Some(x)
        }
      }
    }

    def pop_back(): Option[T] = {
      def iter(n: Cons[T]): Option[T] = {
        n match {
          case Cons(_, Cons(x, Nil())) => { n.next = Nil(); Some(x) }
          case Cons(_, rest: Cons[T]) => iter(rest)
          case Cons(_, Nil()) => None()
        }
      }

      head match {
        case Nil() => None()
        case Cons(x, Nil()) => { head = Nil(); Some(x) }
        case first: Cons[T] => iter(first)
      }
    }
  }

  def f: Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()
    val last = l.pop_back()

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](2))
  }
}
