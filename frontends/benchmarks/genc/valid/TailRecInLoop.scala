import stainless.annotation._
import stainless.lang._
import stainless.io._

object TailRecInLoop {

  /** Counts the zeros of `a` from index `from` on. A loop looks for the next zero, and the
    * recursive call is made from inside that loop, where a `continue` would restart the loop
    * instead of the function.
    */
  def countZeros(a: Array[Int], from: Int, acc: Int): Int = {
    require(0 <= from && from <= a.length && 0 <= acc && acc <= from)
    // The loop calls the function, so its measure must stay below the function's when it starts
    decreases(a.length - from, 1)
    var i: Int = from
    (while (i < a.length) {
      decreases(a.length - i, 0)
      if (a(i) == 0) return countZeros(a, i + 1, acc + 1)
      i += 1
    }).invariant(from <= i && i <= a.length)
    acc
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state = stainless.io.newState
    val a: Array[Int] = Array(1, 0, 0, 2, 0, 3)
    StdOut.println(countZeros(a, 0, 0)) // Expected: 3
  }

}
