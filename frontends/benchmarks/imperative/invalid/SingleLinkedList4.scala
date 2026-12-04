import stainless.lang._
import stainless.annotation._

object SingleLinkedList4 {
  sealed abstract class MutableOption[@mutable T]
  case class MutableSome[@mutable T](var value: T) extends MutableOption[T]
  case class MutableNone[@mutable T]() extends MutableOption[T]

  case class Node(var value: BigInt, var next: MutableOption[Node])

  case class LinkedList(var head: MutableOption[Node]) {
    def push_back(x: BigInt): Unit = {
      def iter(n: Node): Unit = {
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

    def pop_front(): Option[BigInt] = {
      head match {
        case MutableNone() => None()
        case MutableSome(Node(x, rest)) => {
          head = rest
          Some(x)
        }
      }
    }

    def pop_back(): Option[BigInt] = {
      def iter(n: Node): Option[BigInt] = {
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
    val l = LinkedList(MutableNone())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()
    val last = l.pop_back()

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](1))
  }
}
