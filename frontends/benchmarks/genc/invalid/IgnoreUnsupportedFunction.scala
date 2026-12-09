import stainless.annotation.*
import stainless.io.*

object IgnoreUnsupportedFunction:

  // GenC compiles the @ignore functions: they have to be supported, and exceptions are not
  @ignore
  def parse(x: Int): Int =
    try x.toString.toInt
    catch case _: NumberFormatException => 0

  @extern
  def same(x: Int): Int = {
    parse(x)
  }.ensuring(res => res == x)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(same(42))
