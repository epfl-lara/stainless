import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** GenC translates `swap` with a temporary named `tmp`. Here the program
 *  already uses this name, so GenC must pick another one for the temporary
 *  (issue #2096). Before, the temporary was `tmp_N`, where `N` came from a
 *  counter of the JVM: with a variable of that name, the C code did not
 *  compile, or `countSwaps` returned 0.
 */
object SwapFreshNames:

  /** A variable of an enclosing block has the name of the temporary. */
  def countSwaps(a: Array[Int]): Int =
    var tmp: Int = 0
    var i: Int = 0
    var j: Int = a.length - 1
    (while i < j do
      decreases(j - i)
      swap(a, i, a, j)
      tmp += 1
      i += 1
      j -= 1
    )
    .invariant(0 <= i && i <= a.length && -1 <= j && j < a.length && tmp == i)
    tmp

  /** A value of the same block has the name of the temporary. */
  def swapEnds(a: Array[Int]): Int =
    require(a.length >= 2)
    val tmp: Int = a(0)
    swap(a, 0, a, a.length - 1)
    tmp

  /** The same for the `swap` of two cells, and with two temporaries. */
  def swapCells(c1: Cell[Int], c2: Cell[Int], c3: Cell[Int]): Int =
    val tmp: Int = c1.v
    swap(c1, c2)
    swap(c2, c3)
    tmp

  @cCode.`export`
  def main(): Unit =
    implicit val state: State = newState
    val a: Array[Int] = Array(1, 2, 3, 4)
    StdOut.println(countSwaps(a)) // Expected: 2
    StdOut.println(a(0)) // Expected: 4
    StdOut.println(swapEnds(a)) // Expected: 4
    StdOut.println(a(0)) // Expected: 1
    val c1: Cell[Int] = Cell(5)
    val c2: Cell[Int] = Cell(6)
    val c3: Cell[Int] = Cell(7)
    StdOut.println(swapCells(c1, c2, c3)) // Expected: 5
    StdOut.println(c1.v) // Expected: 6
    StdOut.println(c2.v) // Expected: 7
    StdOut.println(c3.v) // Expected: 5
