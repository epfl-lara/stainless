import stainless.annotation._
import stainless.lang._
import stainless.io._

// The parameter `x` of the tail recursive function has the same name and type as a field of the class it builds.
// Rewriting the function to a loop renames the parameter, and must leave the field alone.
object TailRecFieldNamedAsParam {
  case class Pair(x: Int, y: Int)

  def count(x: Int): Pair = {
    require(0 <= x && x <= 10)
    decreases(10 - x)
    if (x >= 10) Pair(x, 0)
    else count(x + 1)
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state = stainless.io.newState
    val p = count(0)
    StdOut.println(p.x + p.y) // Expected: 10
  }
}
