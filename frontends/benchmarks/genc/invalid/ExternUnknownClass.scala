import stainless.annotation.*
import stainless.io.*

object ExternUnknownClass:

  // GenC compiles the body of an @extern function that has no @cCode.function implementation:
  // it cannot use a class that Stainless does not know
  @extern
  def count(x: Int): Int = {
    require(0 <= x)
    val seen = new java.util.ArrayList[String]()
    seen.size() + x
  }.ensuring(res => res == x)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(count(42))
