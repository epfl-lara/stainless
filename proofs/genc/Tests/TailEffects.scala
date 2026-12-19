import stainless.annotation._
import stainless.lang._

object TailEffects {
  @cCode.`export`
  def update(n: Int, a: Array[Int]): Unit = {
    if (n > 0) {
      a(0) = a(0) * 2 + n
      update(n - 1, a)
    }
  }

  @cCode.`export`
  def single(n: Int, a: Array[Int]): Int = {
    var i = n
    while (i > 0) {
      if (i % 2 == 0) {
        a(0) = a(0) + i
        return single(i - 1, a)
      }
      i -= 1
    }
    a(0)
  }

  @cCode.`export`
  def nested(n: Int, a: Array[Int]): Int = {
    var i = n
    while (i > 0) {
      var j = i
      while (j > 0) {
        if (j == 1) {
          a(0) = a(0) + i
          return nested(i - 1, a)
        }
        j -= 1
      }
      i -= 1
    }
    a(0)
  }
}
