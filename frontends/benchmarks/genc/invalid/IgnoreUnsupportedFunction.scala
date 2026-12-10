import stainless.annotation.*
import stainless.io.*

object IgnoreUnsupportedFunction:

  // GenC compiles the @ignore @gencVisible functions: they have to be supported, and exceptions are not
  @ignore @gencVisible
  def parse(x: Int): Int =
    try x.toString.toInt
    catch case _: NumberFormatException => 0

  @extern @gencVisible
  def same(x: Int): Int = {
    parse(x)
  }.ensuring(res => res == x)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(same(42))
