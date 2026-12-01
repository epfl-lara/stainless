import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** The call of a `requireWitness` is never evaluated, so it is not compiled to
 *  C: it can use ghost functions, and types that GenC does not support.
 */
object RequireWitness:

  case class Buffer(data: Array[Int]):
    require(data.length == 4)

  sealed abstract class Nat

  case class Zero() extends Nat

  case class Succ(pred: Nat) extends Nat

  @ghost
  def two(): Int =
    2

  @ghost
  def zeros(): Buffer =
    Buffer(Array.fill(4)(0))

  def toInt(n: Nat): Int =
    n match
      case Zero() => 0
      case Succ(_) => 1

  // The witness calls a ghost function
  @cCode.`export`
  def identity(x: Int): Int =
    require(x >= 0)
    requireWitness(identity(two()))
    x

  // The witness of a function that is not exported builds its argument with a ghost function
  def first(b: Buffer): Int =
    require(b.data(0) >= 0)
    requireWitness(first(zeros()))
    b.data(0)

  // The witness uses a recursive type, which GenC does not support
  def next(x: Int): Int =
    require(0 <= x && x < 100)
    requireWitness {
      val one: Nat = Succ(Zero())
      next(toInt(one))
    }
    x + 1

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    val b: Buffer = Buffer(Array(3, 0, 0, 0))
    StdOut.println(identity(1)) // 1
    StdOut.println(first(b)) // 3
    StdOut.println(next(4)) // 5
