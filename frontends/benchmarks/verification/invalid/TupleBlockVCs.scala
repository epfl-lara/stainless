import stainless.lang._

// Each function has one failing assertion VC.
object TupleBlockVCs {
  // A block of tuple type: its VCs used to come out once per component of the tuple.
  def pair(i: BigInt): (BigInt, BigInt) = {
    val j = i + 1
    assert(j >= 0)
    (j, j)
  }

  // A block of tuple type in an `if` of tuple type, in a block of tuple type: its VCs used to come out
  // once per component of each.
  def nested(i: BigInt, c: Boolean): (BigInt, BigInt) = {
    val j = i + 1
    val p: (BigInt, BigInt) =
      if (c) {
        val k = j + 1
        assert(k >= 0)
        (k, k)
      } else (BigInt(0), BigInt(0))
    (p._2, p._1)
  }
}
