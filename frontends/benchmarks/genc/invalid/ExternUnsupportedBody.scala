import stainless.annotation.*
import stainless.io.*

object ExternUnsupportedBody:

  // GenC compiles the body of an @extern function that has no @cCode.function implementation:
  // it has to be supported, and exceptions are not
  @extern
  def parse(x: Int): Int = {
    require(0 <= x)
    try x.toString.toInt
    catch case _: NumberFormatException => 0
  }.ensuring(res => res == x)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(parse(42))
