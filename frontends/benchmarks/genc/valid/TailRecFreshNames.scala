import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** GenC rewrites a tail recursive function into a loop over a variable named
 *  after each parameter, `i_0` for `i`, and assigns it from a temporary,
 *  `i_0_0`. Here the program already uses these names, so GenC must pick other
 *  ones (issue #2092). Before, the C code did not compile, or looped forever in
 *  `sumWithLocal`.
 */
object TailRecFreshNames:

  /** A local value has the name of the variable of the loop. */
  def sumWithLocal(i: Int, acc: Int): Int =
    require(0 <= i && i <= 10 && 0 <= acc && acc <= 10 * i)
    decreases(10 - i)
    if i >= 10 then acc
    else
      val i_0: Int = acc + i
      sumWithLocal(i + 1, i_0)

  /** A local value has the name of the temporary. */
  def sumWithTemporary(j: Int, acc: Int): Int =
    require(0 <= j && j <= 10 && 0 <= acc && acc <= 10 * j)
    decreases(10 - j)
    if j >= 10 then acc
    else
      val j_0_0: Int = acc + j
      sumWithTemporary(j + 1, j_0_0)

  /** Another parameter has the name of the variable of the loop. */
  def countWithParameter(k: Int, k_0: Int): Int =
    require(0 <= k && k <= 10 && 0 <= k_0 && k_0 <= 2 * k)
    decreases(10 - k)
    if k >= 10 then k_0
    else countWithParameter(k + 1, k_0 + 2)

  def m_0(v: Int): Int =
    require(0 <= v && v < 10)
    v + 1

  /** A called function has the name of the variable of the loop. */
  def countWithFunction(m: Int): Int =
    require(0 <= m && m <= 10)
    decreases(10 - m)
    if m >= 10 then m
    else countWithFunction(m_0(m))

  @cCode.`export`
  def main(): Unit =
    implicit val state: State = newState
    StdOut.println(sumWithLocal(0, 0)) // Expected: 45
    StdOut.println(sumWithTemporary(0, 0)) // Expected: 45
    StdOut.println(countWithParameter(0, 0)) // Expected: 20
    StdOut.println(countWithFunction(0)) // Expected: 10
