import stainless.lang._

object CyclicArgument {
  sealed abstract class Node
  case class Cons(var value: BigInt, var next: Node) extends Node
  case class Nil() extends Node

  def touch(n: Cons): Unit = {
    n.value = 0
  }

  def f: Unit = {
    val n = Cons(1, Nil())
    n.next = n
    touch(n)
  }
}
