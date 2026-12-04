import stainless.lang._
import stainless.annotation._

object SingleLinkedList3Generic {
  sealed abstract class MutableOption[@mutable T]
  case class MutableSome[@mutable T](var value: T) extends MutableOption[T]
  case class MutableNone[@mutable T]() extends MutableOption[T]

  case class Node[T](var value: T, var next: MutableOption[Node[T]])

  case class LinkedList[T](var head: MutableOption[Node[T]]) {
    def push_back(x: T): Unit = {
      def iter(n: Node[T]): Unit = {
        n.next match {
          case MutableNone() => { n.next = MutableSome(Node(x, MutableNone())) }
          case MutableSome(rest) => iter(rest)
        }
      }

      head match {
        case MutableNone() => { head = MutableSome(Node(x, MutableNone())) }
        case MutableSome(n) => iter(n)
      }
    }

    def pop_front(): Option[T] = {
      head match {
        case MutableNone() => None()
        case MutableSome(Node(x, rest)) => {
          head = rest
          Some(x)
        }
      }
    }

    def pop_back(): Option[T] = {
      def iter(n: Node[T]): Option[T] = {
        n.next match {
          case MutableSome(Node(x, MutableNone())) => { n.next = MutableNone(); Some(x) }
          case MutableSome(rest) => iter(rest)
          case MutableNone() => None()
        }
      }

      head match {
        case MutableNone() => None()
        case MutableSome(n) => iter(n)
      }
    }
  }

  def f: Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()
    val last = l.pop_back()

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](2))
  }
}
