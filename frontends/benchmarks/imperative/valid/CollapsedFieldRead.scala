import stainless.lang._

object CollapsedFieldRead {
  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  def readThroughAmbiguous(c: Boolean): Unit = {
    val x: Node = {
      val b = c
      if (b) Nil() else Cons(1, Cons(5, Nil()))
    }
    x match {
      case k: Cons =>
        val y = k.next
        y match {
          case z: Cons => z.value = 42
          case _ => ()
        }
        assert(x == Cons(1, Cons(42, Nil())))
      case _ => ()
    }
  }
}
