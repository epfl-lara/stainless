import stainless.annotation._
import stainless.lang._
import stainless.io._

// As TailRecFieldNamedAsParam, with classes of a sealed hierarchy, which GenC compiles to a tagged union, and two
// parameters named as fields.
object TailRecFieldNamedAsParamSealed {
  sealed abstract class Result
  case class Found(index: Int) extends Result
  case class GaveUp(index: Int, x: Int) extends Result

  def seek(x: Int, index: Int, target: Int): Result = {
    require(0 <= x && x <= 10)
    require(0 <= index && index <= 100)
    decreases(10 - x)
    if (index == target) Found(index)
    else if (x >= 10 || index >= 100) GaveUp(index, x)
    else seek(x + 1, index + 1, target)
  }

  def code(r: Result): Int = r match {
    case Found(index) => index
    case GaveUp(index, x) => if (index <= 100 && 0 <= x && x <= 100) 1000 + 100 * x + index else -1
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state = stainless.io.newState
    StdOut.println(code(seek(0, 0, 7))) // Expected: 7
    StdOut.println(code(seek(0, 0, 50))) // Expected: 2010
  }
}
