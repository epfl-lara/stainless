import stainless.annotation._
import stainless.io._
import stainless.lang._

// Two classes of different objects have the same name, and so do two leaves of different class hierarchies.
// GenC names each of them after its object too, and uses these names for the tuples and for the
// instantiations of the generic definitions.
object C {
  case class P(x: Int, y: Int)
}

object D {
  case class P(a: Long, b: Int)
}

object Stack {
  sealed abstract class S

  case class Empty() extends S

  case class Push(top: Int) extends S
}

object Queue {
  sealed abstract class Q

  case class First(head: Int) extends Q

  case class Empty() extends Q
}

object NameClashClasses {
  case class Box[T](value: T, count: Int)

  def first[T](box: Box[T]): T = box.value

  def swap(pair: (C.P, D.P)): (D.P, C.P) = (pair._2, pair._1)

  def stackSize(s: Stack.S): Int = s match {
    case Stack.Empty() => 0
    case Stack.Push(_) => 1
  }

  def queueSize(q: Queue.Q): Int = q match {
    case Queue.First(_) => 1
    case Queue.Empty() => 0
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state: State = newState
    val c: C.P = C.P(1, 2)
    val d: D.P = D.P(1099511627776L, 7)
    val boxC: Box[C.P] = Box(c, 1)
    val boxD: Box[D.P] = Box(d, 2)
    val swapped: (D.P, C.P) = swap((first(boxC), first(boxD)))
    StdOut.println(swapped._2.x) // Expected: 1
    StdOut.println(swapped._2.y) // Expected: 2
    StdOut.println(if (swapped._1.a == 1099511627776L) 1 else 0) // Expected: 1
    StdOut.println(swapped._1.b) // Expected: 7
    StdOut.println(stackSize(Stack.Empty())) // Expected: 0
    StdOut.println(stackSize(Stack.Push(4))) // Expected: 1
    StdOut.println(queueSize(Queue.Empty())) // Expected: 0
    StdOut.println(queueSize(Queue.First(5))) // Expected: 1
  }
}
