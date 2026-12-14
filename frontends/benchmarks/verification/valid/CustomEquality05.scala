import stainless.lang._
import stainless.collection._

// A map backed by a list, where the order of the bindings does not matter.
// The type arguments are not types with a custom equality, so the generic class is allowed.
object CustomEquality05 {
  case class ListMap[K, V](toList: List[(K, V)]) {
    override def equals(that: Any): Boolean = that match {
      case m: ListMap[K, V] @unchecked => toList.content == m.toList.content
      case _ => false
    }
  }

  def test(): Unit = {
    val m1 = ListMap(List((1, true), (2, false)))
    val m2 = ListMap(List((2, false), (1, true)))
    val m3 = ListMap(List((1, true), (2, true)))
    assert(m1 == m2)
    assert(m1 != m3)
  }

  def reordered[K, V](a: (K, V), b: (K, V)): Unit = {
    assert(ListMap(List(a, b)) == ListMap(List(b, a)))
  }
}
