import stainless.lang.*
import stainless.annotation.*
import stainless.collection.*
import stainless.io.*

/** `LArray`s in C: GenC compiles the array that verification does not see (it is `@ignore @gencVisible`), and the
 *  bodies of the methods on `Int` indices (they are `@extern @gencVisible`), while verification only uses their
 *  contracts, on the `List` of the elements of the array.
 *
 *  `LArray(size, default)` is `inline` for Scala, so that the array is created in the function that uses it, as GenC
 *  does not support returning arrays.
 */
object LArrayGenC:

  /** Sets the last element of `a`, which GenC passes by pointer. */
  def setLast(a: LArray[Int], v: Int): Unit =
    require(0 < a.isize)
    a(a.isize - 1) = v

  def printLArrays(n: Int)(implicit @ghost state: State): Unit =
    require(2 <= n && n <= 10)

    val a = LArray[Int](n, 7)
    StdOut.println(a.isize) // n
    StdOut.println(a(1)) // 7

    a(1) = 3
    StdOut.println(a(0)) // 7
    StdOut.println(a(1)) // 3

    setLast(a, 4)
    StdOut.println(a(1)) // 3
    StdOut.println(a(n - 1)) // 4

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    printLArrays(5)
