import stainless.lang._
import stainless.collection._

object MutableMapUpdated {
  def f(m: MutableListMap[BigInt, BigInt]) = {
    val m1 = MutableListMap(m.underlying)
    m(0) = 5
    assert(m == MutableListMap(m1.underlying + (BigInt(0), BigInt(5))))
  }
}
