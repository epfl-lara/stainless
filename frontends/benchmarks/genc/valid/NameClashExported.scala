import stainless.annotation._
import stainless.io._
import stainless.lang._

// The exported definitions and those annotated with `@cCode.noMangling` keep their names in C, whatever the
// other definitions: GenC names the others after their objects too. The overloads of an object cannot be told
// apart by their object, and are numbered.
object Helper {
  case class Point(x: Int, z: Int)

  def step(x: Int): Int = if (0 <= x && x < 1000) x + 1 else x

  @cCode.noMangling
  def twice(x: Int): Int = if (0 <= x && x < 1000) x + x else x

  def half(x: Int): Int = x / 2

  def half(x: Long): Long = x / 2
}

object NameClashExported {
  @cCode.`export`
  case class Point(x: Int, y: Int)

  @cCode.`export`
  def step(x: Int): Int = if (0 <= x && x < 1000) x + 2 else x

  def twice(x: Int): Int = if (0 <= x && x < 1000) 2 * x + 1 else x

  def half(x: Int): Int = x / 2 + 1

  @cCode.`export`
  def main(): Unit = {
    implicit val state: State = newState
    val exported: Point = Point(1, 2)
    val helper: Helper.Point = Helper.Point(3, 4)
    StdOut.println(exported.x) // Expected: 1
    StdOut.println(helper.x) // Expected: 3
    StdOut.println(helper.z) // Expected: 4
    StdOut.println(step(1)) // Expected: 3
    StdOut.println(Helper.step(1)) // Expected: 2
    StdOut.println(twice(4)) // Expected: 9
    StdOut.println(Helper.twice(4)) // Expected: 8
    StdOut.println(half(8)) // Expected: 5
    StdOut.println(Helper.half(8)) // Expected: 4
    StdOut.println(if (Helper.half(1099511627776L) == 549755813888L) 1 else 0) // Expected: 1
  }
}
