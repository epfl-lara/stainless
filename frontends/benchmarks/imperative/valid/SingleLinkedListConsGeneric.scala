import stainless.lang._
import stainless.collection.List

object SingleLinkedListConsGeneric {
  class OutOfBoundException extends Exception

  sealed abstract class Node[T]
  case class Cons[T](var value: T, var next: Node[T]) extends Node[T]
  case class Nil[T]() extends Node[T]

  def length[T](node: Node[T]): BigInt = {
    decreases(node)

    node match {
      case Cons(_, rest) => 1 + length(rest)
      case Nil() => BigInt(0)
    }
  }.ensuring(_ >= 0)

  case class LinkedList[T](var head: Node[T]) {
    def toList: List[T] = {
      def iter(node: Node[T]): List[T] = {
        decreases(node)

        node match {
          case Cons(x, rest) => x :: iter(rest)
          case Nil() => List[T]()
        }
      }

      iter(head)
    }

    def push_front(x: T): Unit = {
      head = Cons(x, head)
    }

    def push_back(x: T): Unit = {
      def iter(n: Cons[T]): Unit = {
        n match {
          case Cons(_, Nil()) => { n.next = Cons(x, Nil()) }
          case Cons(_, rest: Cons[T]) => iter(rest)
        }
      }

      head match {
        case Nil() => { head = Cons(x, Nil()) }
        case x: Cons[T] => iter(x)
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

        case x: Cons[T] => iter(x)
      }
    }

    def insert(i: BigInt, x: T): Unit = {
      require(i >= 0 && i <= length(head))

      def iter(node: Node[T], index: BigInt): Unit = {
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

      def iter(node: Node[T], index: BigInt): Unit = {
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

    def map[U](f: T => U): LinkedList[U] = {
      def iter(node: Node[T]): Node[U] = {
        decreases(node)

        node match {
          case Cons(x, rest) => Cons(f(x), iter(rest))
          case Nil() => Nil[U]()
        }
      }

      LinkedList(iter(head))
    }

    def flatMap[U](f: T => LinkedList[U]): LinkedList[U] = {
      def append(node: Node[U], target: LinkedList[U]): Unit = {
        decreases(node)

        node match {
          case Cons(x, rest) => { target.push_back(x); append(rest, target) }
          case Nil() => ()
        }
      }

      def iter(node: Node[T], target: LinkedList[U]): Unit = {
        decreases(node)

        node match {
          case Cons(x, rest) => { append(f(x).head, target); iter(rest, target) }
          case Nil() => ()
        }
      }

      val result = LinkedList[U](Nil())
      iter(head, result)
      result
    }

    def fold[B](z: B)(f: (B, T) => B): B = {
      def iter(node: Node[T], acc: B): B = {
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
    val l = LinkedList[BigInt](Nil())
    l.push_back(1)
    l.push_back(2)
    l.push_front(0)

    assert(l.toList == List[BigInt](0, 1, 2))
  }

  def popThenRead(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()
    val last = l.pop_back()

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](2))
    assert(l.toList == List[BigInt](1))
  }

  def popFrontThenRead(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()

    assert(first == Some[BigInt](0))
    assert(l.toList == List[BigInt](1, 2))
  }

  def popBackThenRead(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val last = l.pop_back()

    assert(last == Some[BigInt](2))
    assert(l.toList == List[BigInt](0, 1))
  }

  def insertThenRemove(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(2)
    l.insert(1, 1)

    assert(l.toList == List[BigInt](0, 1, 2))

    l.remove(1)

    assert(l.toList == List[BigInt](0, 2))
  }

  def mapThenFold(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(1)
    l.push_back(2)

    val mapped = l.map(x => x * 10)

    assert(mapped.toList == List[BigInt](10, 20))
    assert(mapped.fold(BigInt(0))((acc, x) => acc + x) == 30)
  }

  def flatMapThenRead(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(1)
    l.push_back(2)

    val doubled = l.flatMap(x => LinkedList(Cons(x, Cons(x, Nil()))))

    assert(doubled.toList == List[BigInt](1, 1, 2, 2))
  }

  def mutateThroughHead(): Unit = {
    val l = LinkedList[BigInt](Nil())
    l.push_back(0)
    l.push_back(1)

    val first = l.head.asInstanceOf[Cons[BigInt]]
    first.value = 10

    assert(l.toList == List[BigInt](10, 1))
  }
}
