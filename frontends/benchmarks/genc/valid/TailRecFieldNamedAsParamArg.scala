import stainless.annotation._
import stainless.lang._
import stainless.io._

// As TailRecFieldNamedAsParam, where the class is built in the arguments of the recursive call, is the type of a
// parameter whose fields are read, and is generic.
object TailRecFieldNamedAsParamArg {
  case class Acc[T](x: Int, last: T)

  def sum(x: Int, acc: Acc[Int]): Acc[Int] = {
    require(0 <= x && x <= 10)
    require(0 <= acc.x && acc.x <= 10 * x)
    decreases(10 - x)
    if (x >= 10) acc
    else sum(x + 1, Acc(acc.x + x, x))
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state = stainless.io.newState
    val acc = sum(0, Acc(0, 0))
    StdOut.println(acc.x) // Expected: 45
    StdOut.println(acc.last) // Expected: 9
  }
}
