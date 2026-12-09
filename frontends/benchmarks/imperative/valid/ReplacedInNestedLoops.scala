import stainless.lang._

object ReplacedInNestedLoops {
  final class Box(var arr: Array[Int])

  // After the loop, `b.arr` is either the array from before the call or one that the loop allocated
  def replaceInLoop(b: Box, n: Int): Unit = {
    require(0 <= n)
    var j = 0
    (while (j < n) {
      decreases(n - j)
      b.arr = Array.fill(3)(0)
      j += 1
    }).invariant(0 <= j && j <= n)
  }

  // At each iteration, what `b` reaches must still be a tree for the call
  def outer(b: Box, n: Int): Unit = {
    require(0 <= n)
    var k = 0
    (while (k < n) {
      decreases(n - k)
      replaceInLoop(b, 2)
      k += 1
    }).invariant(0 <= k && k <= n)
  }
}
