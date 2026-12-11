import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** GenC binds the operands of `|` to temporaries named `norm_0`, `norm_1`, ...
 *  Here the program already uses the first of these names, so GenC must skip it
 *  (issue #2092). Before, the C code declared `norm_0` twice.
 */
object NormalisationFreshNames:

  def lowBit(c: Boolean, a: Int): Int =
    val norm_0: Int = a
    norm_0 | (if c then 1 else 0)

  @cCode.`export`
  def main(): Unit =
    implicit val state: State = newState
    StdOut.println(lowBit(true, 4)) // Expected: 5
