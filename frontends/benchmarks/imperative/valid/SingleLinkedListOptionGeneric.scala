import stainless.lang._
import stainless.annotation._
import stainless.collection.List

object SingleLinkedListOptionGeneric {
  class OutOfBoundException extends Exception

  sealed abstract class MutableOption[@mutable T] {
    def isDefined: Boolean = this.isInstanceOf[MutableSome[T]]

    def isEmpty: Boolean = !isDefined

    def get: T = {
      require(isDefined)

      this.asInstanceOf[MutableSome[T]].value
    }
  }

  case class MutableSome[@mutable T](var value: T) extends MutableOption[T]
  case class MutableNone[@mutable T]() extends MutableOption[T]

  case class Node[T](var value: T, var next: MutableOption[Node[T]])

  def length[T](node: MutableOption[Node[T]]): BigInt = {
    node match {
      case MutableSome(Node(_, rest)) => 1 + length(rest)
      case MutableNone() => BigInt(0)
    }
  }.ensuring(_ >= 0)

  case class LinkedList[T](var head: MutableOption[Node[T]]) {
    def toList: List[T] = {
      def iter(node: MutableOption[Node[T]]): List[T] = {
        node match {
          case MutableSome(Node(x, rest)) => x :: iter(rest)
          case MutableNone() => List[T]()
        }
      }

      iter(head)
    }

    def push_front(x: T): Unit = {
      head = MutableSome(Node(x, head))
    }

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
        case MutableSome(Node(x, MutableNone())) => { head = MutableNone(); Some(x) }

        case MutableSome(n) => iter(n)
      }
    }

    def insert(i: BigInt, x: T): Unit = {
      require(i >= 0 && i <= length(head))

      def iter(node: MutableOption[Node[T]], index: BigInt): Unit = {
        require(index >= 0 && i >= index && i - index < length(node))
        node match {
          case MutableSome(a @ Node(_, rest)) if i == index => { a.next = MutableSome(Node(x, rest)) }

          case MutableSome(Node(_, rest)) => iter(rest, index + 1)
          case MutableNone() => throw new OutOfBoundException
        }
      }


      head match {
        case _ if i == 0 => { head = MutableSome(Node(x, head)) }

        case x => iter(x, 1)
      }
    }

    def remove(i: BigInt): Unit = {
      require(i >= 0 && i < length(head))

      def iter(node: MutableOption[Node[T]], index: BigInt): Unit = {
        require(index >= 0 && i >= index && i - index < length(node) - 1)
        
        node match {
          case MutableSome(a @ Node(_, MutableSome(Node(_, rest)))) if i == index => { a.next = rest }

          case MutableSome(Node(_, rest)) => iter(rest, index + 1)
          case MutableNone() => throw new OutOfBoundException
        }
      }

      head match {
        case MutableSome(Node(_, rest)) if i == 0 => { head = rest }
        case MutableNone() => throw new OutOfBoundException

        case x => iter(x, 1)
      }
    }

    def map[U](f: T => U): LinkedList[U] = {
      def iter(node: MutableOption[Node[T]]): MutableOption[Node[U]] = {
        node match {
          case MutableSome(Node(x, rest)) => MutableSome(Node(f(x), iter(rest)))
          case MutableNone() => MutableNone[Node[U]]()
        }
      }

      LinkedList(iter(head))
    }

    def flatMap[U](f: T => LinkedList[U]): LinkedList[U] = {
      def append(node: MutableOption[Node[U]], target: LinkedList[U]): Unit = {
        node match {
          case MutableSome(Node(x, rest)) => { target.push_back(x); append(rest, target) }
          case MutableNone() => ()
        }
      }

      def iter(node: MutableOption[Node[T]], target: LinkedList[U]): Unit = {
        node match {
          case MutableSome(Node(x, rest)) => { append(f(x).head, target); iter(rest, target) }
          case MutableNone() => ()
        }
      }

      val result = LinkedList[U](MutableNone())
      iter(head, result)
      result
    }

    def fold[B](z: B)(f: (B, T) => B): B = {
      def iter(node: MutableOption[Node[T]], acc: B): B = {
        node match {
          case MutableSome(Node(x, rest)) => iter(rest, f(acc, x))
          case MutableNone() => acc
        }
      }

      iter(head, z)
    }
  }

  def pushThenRead(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(1)
    l.push_back(2)
    l.push_front(0)

    assert(l.toList == List[BigInt](0, 1, 2))
  }

  def popThenRead(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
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
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val first = l.pop_front()

    assert(first == Some[BigInt](0))
    assert(l.toList == List[BigInt](1, 2))
  }

  def popBackThenRead(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(0)
    l.push_back(1)
    l.push_back(2)

    val last = l.pop_back()

    assert(last == Some[BigInt](2))
    assert(l.toList == List[BigInt](0, 1))
  }

  def insertThenRemove(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(0)
    l.push_back(2)
    l.insert(1, 1)

    assert(l.toList == List[BigInt](0, 1, 2))

    l.remove(1)

    assert(l.toList == List[BigInt](0, 2))
  }

  def mapThenFold(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(1)
    l.push_back(2)

    val mapped = l.map(x => x * 10)

    assert(mapped.toList == List[BigInt](10, 20))
    assert(mapped.fold(BigInt(0))((acc, x) => acc + x) == 30)
  }

  def flatMapThenRead(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(1)
    l.push_back(2)

    val doubled = l.flatMap(x => LinkedList(MutableSome(Node(x, MutableSome(Node(x, MutableNone()))))))

    assert(doubled.toList == List[BigInt](1, 1, 2, 2))
  }

  def mutateThroughHead(): Unit = {
    val l = LinkedList[BigInt](MutableNone())
    l.push_back(0)
    l.push_back(1)

    val first = l.head.get
    first.value = 10

    assert(l.toList == List[BigInt](10, 1))
  }
}
