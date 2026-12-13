import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** For an array, GenC declares variables named `stainless_buffer_N`,
 *  `stainless_length_N` and `stainless_i_N`: the buffer of the array, its
 *  length and the index of the loop that fills it. Here the program already
 *  uses the names that these variables had, so GenC must pick other ones (issue
 *  #2095). Before, `first` did not compile, `size` read its length before it
 *  was initialized and `third` filled its array with the indices.
 */
object ArrayFreshNames:

  /** A value has the name of the buffer. */
  def first(): Int =
    val stainless_buffer_0: Int = 1
    val a: Array[Int] = Array(10, 20, 30)
    a(0) + stainless_buffer_0

  /** A parameter has the name of the length. */
  def size(stainless_length_0: Int): Int =
    require(0 < stainless_length_0 && stainless_length_0 <= 10)
    if stainless_length_0 >= 3 then
      val a: Array[Int] = Array.fill(stainless_length_0)(0)
      a.length
    else 0

  /** A parameter has the name of the index. */
  def third(stainless_i_1: Int, n: Int): Int =
    require(0 < n && n <= 10)
    if n >= 3 then
      val a: Array[Int] = Array.fill(n)(stainless_i_1)
      a(2)
    else stainless_i_1

  @cCode.`export`
  def main(): Unit =
    implicit val state: State = newState
    StdOut.println(first()) // Expected: 11
    StdOut.println(size(5)) // Expected: 5
    StdOut.println(third(7, 5)) // Expected: 7
