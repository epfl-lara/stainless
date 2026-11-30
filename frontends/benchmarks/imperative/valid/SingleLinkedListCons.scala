import stainless.lang._
import stainless.collection.List

object SingleLinkedListCons {
  class OutOfBoundException extends Exception

  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  def length(node: Node): BigInt = {
    decreases(node)

    node match {
      case Cons(_, rest) => 1 + length(rest)
      case Nil() => BigInt(0)
    }
  }.ensuring(_ >= 0)

  case class LinkedList(var head: Node) {
    def toList: List[BigInt] = {
      def iter(node: Node): List[BigInt] = {
        decreases(node)

        node match {
          case Cons(x, rest) => x :: iter(rest)
          case Nil() => List[BigInt]()
        }
      }

      iter(head)
    }

    def push_front(x: BigInt): Unit = {
      head = Cons(x, head)
    }

    def push_back(x: BigInt): Unit = {
      def iter(n: Cons): Unit = {
        n match {
          case Cons(_, Nil()) => { n.next = Cons(x, Nil()) }
          case Cons(_, rest: Cons) => iter(rest)
        }
      }

      head match {
        case Nil() => { head = Cons(x, Nil()) }
        case x: Cons => iter(x)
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

        case x: Cons => iter(x)
      }
    }

    def insert(i: BigInt, x: BigInt): Unit = {
      require(i >= 0 && i <= length(head))

      def iter(node: Node, index: BigInt): Unit = {
        require(index >= 0 && i >= index && i - index < length(node))
        decreases(node)

        node match {
          case a @ Cons(_, rest) if i == index => { a.next = Cons(x, rest) }

          case Cons(_, rest) => iter(rest, index + 1)
          case Nil() => throw new OutOfBoundException
        }
      }


      head match {
        case _ if i == 0 => { head = Cons(x, head) }

        case x => iter(x, 1)
      }
    }

    def remove(i: BigInt): Unit = {
      require(i >= 0 && i < length(head))

      def iter(node: Node, index: BigInt): Unit = {
        require(index >= 0 && i >= index && i - index < length(node) - 1)
        decreases(node)

        node match {
          case a @ Cons(_, Cons(_, rest)) if i == index => { a.next = rest }

          case Cons(_, rest) => iter(rest, index + 1)
          case Nil() => throw new OutOfBoundException
        }
      }

      head match {
        case Cons(_, rest) if i == 0 => { head = rest }
        case Nil() => throw new OutOfBoundException

        case x => iter(x, 1)
      }
    }

    def map(f: BigInt => BigInt): LinkedList = {
      def iter(node: Node): Node = {
        decreases(node)

        node match {
          case Cons(x, rest) => Cons(f(x), iter(rest))
          case Nil() => Nil()
        }
      }

      LinkedList(iter(head))
    }

    def flatMap(f: BigInt => LinkedList): LinkedList = {
      def append(node: Node, target: LinkedList): Unit = {
        decreases(node)

        node match {
          case Cons(x, rest) => { target.push_back(x); append(rest, target) }
          case Nil() => ()
        }
      }

      def iter(node: Node, target: LinkedList): Unit = {
        decreases(node)

        node match {
          case Cons(x, rest) => { append(f(x).head, target); iter(rest, target) }
          case Nil() => ()
        }
      }

      val result = LinkedList(Nil())
      iter(head, result)
      result
    }

    def fold[B](z: B)(f: (B, BigInt) => B): B = {
      def iter(node: Node, acc: B): B = {
        decreases(node)

        node match {
          case Cons(x, rest) => iter(rest, f(acc, x))
          case Nil() => acc
        }
      }

      iter(head, z)
    }
  }

  def pushThenRead(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(1)
    l.push_back(2)
    l.push_front(0)

    assert(l.toList == List[BigInt](0, 1, 2))
  }

  // Known limitation: pop_back after pop_front on the same list is rejected with
  // "an object is reachable through two different paths of this call's arguments".
  // See extraction/invalid/SingleLinkedList1.
  //
  // def popThenRead(): Unit = {
  //   val l = LinkedList(Nil())
  //   l.push_back(0)
  //   l.push_back(1)
  //   l.push_back(2)
  //
  //   val first = l.pop_front()
  //   val last = l.pop_back()
  //
  //   assert(first == Some[BigInt](0))
  //   assert(last == Some[BigInt](2))
  //   assert(l.toList == List[BigInt](1))
  // }

  def popFrontThenRead(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()

    assert(first == Some[BigInt](0))
    assert(l.toList == List[BigInt](1, 2))
  }

  def popBackThenRead(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val last = l.pop_back()

    assert(last == Some[BigInt](2))
    assert(l.toList == List[BigInt](0, 1))
  }

  def insertThenRemove(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(0)
    l.push_back(2)
    l.insert(1, 1)

    assert(l.toList == List[BigInt](0, 1, 2))

    l.remove(1)

    assert(l.toList == List[BigInt](0, 2))
  }

  def mapThenFold(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(1)
    l.push_back(2)

    val mapped = l.map(x => x * 10)

    assert(mapped.toList == List[BigInt](10, 20))
    assert(mapped.fold(BigInt(0))((acc, x) => acc + x) == 30)
  }

  def flatMapThenRead(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(1)
    l.push_back(2)

    val doubled = l.flatMap(x => LinkedList(Cons(x, Cons(x, Nil()))))

    assert(doubled.toList == List[BigInt](1, 1, 2, 2))
  }

  def mutateThroughHead(): Unit = {
    val l = LinkedList(Nil())
    l.push_back(0)
    l.push_back(1)

    val first = l.head.asInstanceOf[Cons]
    first.value = 10

    assert(l.toList == List[BigInt](10, 1))
  }
}
