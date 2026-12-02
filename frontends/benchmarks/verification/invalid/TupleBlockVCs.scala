import stainless.lang._

// The array read of each function has one VC, which is invalid (`i` can be negative).
object TupleBlockVCs {
  // A block of tuple type: its VCs used to come out once per component of the tuple.
  def pair(a: Array[Int], i: Int): (Int, Int) = {
    require(i < a.length)
    val j = i
    val x = a(j)
    (x, x)
  }

  // A block of tuple type in an `if` of tuple type, in a block of tuple type: its VCs used to come
  // out once per component of each.
  def nested(a: Array[Int], i: Int, c: Boolean): (Int, Int) = {
    require(i < a.length)
    val j = i
    val p: (Int, Int) =
      if (c) {
        val k = j
        val x = a(k)
        (x, x)
      } else (0, 0)
    (p._2, p._1)
  }
}
