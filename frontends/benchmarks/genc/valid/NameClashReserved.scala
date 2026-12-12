import stainless.annotation._
import stainless.io._
import stainless.lang._

// The definitions have the names of keywords of C, of keywords that later versions of C add, and of functions,
// macros and types of the standard headers that the generated code includes (`stdio.h` as the program prints).
// GenC names the definitions at file scope after their object too, and numbers the variables and the fields.
object NameClashReserved {
  case class FILE(EOF: Int, size_t: Int)

  def remove(x: Int): Int = if (0 <= x && x < 1000) x - 1 else x

  def strlen(NULL: Int, INT_MAX: Int): Int = if (NULL < INT_MAX) NULL else INT_MAX

  def register(typeof: Int, nullptr: Int): Int = if (typeof < nullptr) nullptr else typeof

  // `rand` is a function of `stdlib.h`, which the generated code does not include
  def rand(x: Int): Int = if (0 <= x && x < 1000) x + 3 else x

  @cCode.`export`
  def main(): Unit = {
    implicit val state: State = newState
    val stdout: FILE = FILE(4, 5)
    val printf: Int = remove(3)
    StdOut.println(printf) // Expected: 2
    StdOut.println(strlen(7, 9)) // Expected: 7
    StdOut.println(register(7, 9)) // Expected: 9
    StdOut.println(rand(3)) // Expected: 6
    StdOut.println(stdout.EOF) // Expected: 4
    StdOut.println(stdout.size_t) // Expected: 5
  }
}
