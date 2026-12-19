import stainless.annotation._

object TailCalls {
  // The parameter x_0 reserves a likely fresh name. Both recursive calls
  // need the old x after the next x has already been computed.
  // The base case is inside a branch so the general loop remains covered.
  @cCode.`export`
  def rotate(n: Int, x: Int, y: Int, x_0: Int): Int =
    if (n == 1) rotate(n - 1, y, x, x_0)
    else if (n <= 0) x
    else rotate(n - 2, y, x_0, x)
}
