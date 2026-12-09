import stainless.lang._
import stainless.annotation._

object ReallocatedInNestedLoops {
  // A buffer whose array is replaced by a bigger one when it is full
  final class Buffer(private var arr: Array[Int], private var n: Int) {
    require(0 <= n && n <= arr.length && 0 < arr.length && arr.length < 1000)

    def size: Int = n

    def push(x: Int): Unit = {
      require(n < 999)
      if (n == arr.length) arr = Array.fill(arr.length + 1)(0)
      arr(n) = x
      n += 1
    }.ensuring(_ => size == old(this).size + 1)

    def pop(): Int = {
      require(n > 0)
      n -= 1
      arr(n)
    }.ensuring(_ => size == old(this).size - 1)
  }

  // Pushes twice, in a loop: the buffer may hold its array from before the call or one the loop allocated
  def pushTwice(b: Buffer, x: Int): Unit = {
    require(b.size < 990)
    val s0 = b.size
    var j = 0
    (while (j < 2) {
      decreases(2 - j)
      b.push(x)
      j += 1
    }).invariant(0 <= j && j <= 2 && b.size == s0 + j)
  }.ensuring(_ => b.size == old(b).size + 2)

  def take(b: Buffer): Int = {
    require(b.size > 0)
    b.pop()
  }.ensuring(_ => b.size == old(b).size - 1)

  // Calls `pushTwice` in a loop: the loop must not see the arrays of its earlier iterations as several objects that `b` reaches
  def run(b: Buffer, n: Int): Unit = {
    require(0 <= n && n < 100 && b.size == 1)
    var k = 0
    (while (k < n) {
      decreases(n - k)
      val x = take(b)
      pushTwice(b, x)
      k += 1
    }).invariant(0 <= k && k <= n && 1 <= b.size && b.size <= 1 + k)
  }
}
