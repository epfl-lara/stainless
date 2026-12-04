import stainless.lang._
import stainless.collection.List

object SingleLinkedListCons2 {
  class OutOfBoundException extends Exception

  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  case class LinkedList(var head: Node)

  def length(node: Node): BigInt = {
    decreases(node)

    node match {
      case Cons(_, rest) => 1 + length(rest)
      case Nil() => BigInt(0)
    }
  }.ensuring(_ >= 0)

  def toList(l: LinkedList): List[BigInt] = {
    def iter(node: Node): List[BigInt] = {
      decreases(node)

      node match {
        case Cons(x, rest) => x :: iter(rest)
        case Nil() => List[BigInt]()
      }
    }

    iter(l.head)
  }

  def push_front(l: LinkedList, x: BigInt): Unit = {
    l.head = Cons(x, l.head)
  }

  def push_back(l: LinkedList, x: BigInt): Unit = {
    def iter(n: Cons): Unit = {
      n match {
        case Cons(_, Nil()) => { n.next = Cons(x, Nil()) }
        case Cons(_, rest: Cons) => iter(rest)
      }
    }

    l.head match {
      case Nil() => { l.head = Cons(x, Nil()) }
      case first: Cons => iter(first)
    }
  }

  def pop_front(l: LinkedList): Option[BigInt] = {
    l.head match {
      case Nil() => None()
      case Cons(x, rest) => {
        l.head = rest
        Some(x)
      }
    }
  }

  def pop_back(l: LinkedList): Option[BigInt] = {
    def iter(n: Cons): Option[BigInt] = {
      n match {
        case Cons(_, Cons(x, Nil())) => { n.next = Nil(); Some(x) }
        case Cons(_, rest: Cons) => iter(rest)
        case Cons(_, Nil()) => None()
      }
    }

    l.head match {
      case Nil() => None()
      case Cons(x, Nil()) => { l.head = Nil(); Some(x) }
      case first: Cons => iter(first)
    }
  }

  def insert(l: LinkedList, i: BigInt, x: BigInt): Unit = {
    require(i >= 0 && i <= length(l.head))

    def iter(node: Node, index: BigInt): Unit = {
      require(index >= 0 && i >= index && i - index < length(node))
      decreases(node)

      node match {
        case a @ Cons(_, rest) if i == index => { a.next = Cons(x, rest) }
        case Cons(_, rest) => iter(rest, index + 1)
        case Nil() => throw new OutOfBoundException
      }
    }

    l.head match {
      case _ if i == 0 => { l.head = Cons(x, l.head) }
      case first => iter(first, 1)
    }
  }

  def remove(l: LinkedList, i: BigInt): Unit = {
    require(i >= 0 && i < length(l.head))

    def iter(node: Node, index: BigInt): Unit = {
      require(index >= 0 && i >= index && i - index < length(node) - 1)
      decreases(node)

      node match {
        case a @ Cons(_, Cons(_, rest)) if i == index => { a.next = rest }
        case Cons(_, rest) => iter(rest, index + 1)
        case Nil() => throw new OutOfBoundException
      }
    }

    l.head match {
      case Cons(_, rest) if i == 0 => { l.head = rest }
      case Nil() => throw new OutOfBoundException
      case first => iter(first, 1)
    }
  }

  def map(l: LinkedList, f: BigInt => BigInt): LinkedList = {
    def iter(node: Node): Node = {
      decreases(node)

      node match {
        case Cons(x, rest) => Cons(f(x), iter(rest))
        case Nil() => Nil()
      }
    }

    LinkedList(iter(l.head))
  }

  def flatMap(l: LinkedList, f: BigInt => LinkedList): LinkedList = {
    def append(node: Node, target: LinkedList): Unit = {
      decreases(node)

      node match {
        case Cons(x, rest) => { push_back(target, x); append(rest, target) }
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
    iter(l.head, result)
    result
  }

  def fold[B](l: LinkedList, z: B)(f: (B, BigInt) => B): B = {
    def iter(node: Node, acc: B): B = {
      decreases(node)

      node match {
        case Cons(x, rest) => iter(rest, f(acc, x))
        case Nil() => acc
      }
    }

    iter(l.head, z)
  }

  def pushThenRead(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 1)
    push_back(l, 2)
    push_front(l, 0)

    assert(toList(l) == List[BigInt](0, 1, 2))
  }

  def popThenRead(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 0)
    push_back(l, 1)
    push_back(l, 2)

    val first = pop_front(l)
    val last = pop_back(l)

    assert(first == Some[BigInt](0))
    assert(last == Some[BigInt](2))
    assert(toList(l) == List[BigInt](1))
  }

  def insertThenRemove(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 0)
    push_back(l, 2)
    insert(l, 1, 1)

    assert(toList(l) == List[BigInt](0, 1, 2))

    remove(l, 1)

    assert(toList(l) == List[BigInt](0, 2))
  }

  def mapThenFold(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 1)
    push_back(l, 2)

    val mapped = map(l, x => x * 10)

    assert(toList(mapped) == List[BigInt](10, 20))
    assert(fold(mapped, BigInt(0))((acc, x) => acc + x) == 30)
  }

  def flatMapThenRead(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 1)
    push_back(l, 2)

    val doubled = flatMap(l, x => LinkedList(Cons(x, Cons(x, Nil()))))

    assert(toList(doubled) == List[BigInt](1, 1, 2, 2))
  }

  def mutateThroughHead(): Unit = {
    val l = LinkedList(Nil())
    push_back(l, 0)
    push_back(l, 1)

    val first = l.head.asInstanceOf[Cons]
    first.value = 10

    assert(toList(l) == List[BigInt](10, 1))
  }
}
