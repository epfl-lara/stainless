import stainless.lang._
import stainless.collection._

object ImmutableValues {
  def f(m: MutableListMap[BigInt, BigInt]): Unit = {
    require(m.contains(0))
    val x = m(0)
    m(0) = x
    val c = MutableListMap(m.underlying + (BigInt(0), BigInt(1)))

    m(0) = 7

    assert(c(0) == 1)
  }
}
