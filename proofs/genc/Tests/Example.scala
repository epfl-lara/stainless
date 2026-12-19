import stainless.annotation._
import stainless.lang._

object Example {
  @cCode.`export`
  def triangular(n: Int): Int = {
    var i = 0
    var s = 0
    while (i < n) {
      i += 1
      s += i
    }
    s
  }

  def accumulate(n: Int, acc: Int): Int =
    if (n <= 0) acc else accumulate(n - 1, acc + n)

  @cCode.`export`
  def viaCall(n: Int): Int = accumulate(n, 0)

  @cCode.`export`
  def arraySum(n: Int): Int = {
    val a = Array(n, 2, 3)
    a(1) = a(0) + a(2)
    a(1) + a.length
  }
}
