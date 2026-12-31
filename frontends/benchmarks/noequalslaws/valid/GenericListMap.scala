import stainless.lang._
import stainless.collection._

// A map backed by a list, where the order of the bindings does not matter.
// The type arguments are not types with a custom equality, so the generic class is allowed.
// The laws of `EqualsLaws` need the type test `ListMap[K, V]` to hold for a `ListMap[K, V]`, which checks the type
// of every binding of the list: the solver does not prove it. With `--equals-laws=false`, the class does not have to
// extend `EqualsLaws`.
object GenericListMap {
  class ListMap[K, V](val toList: List[(K, V)]) {
    override def equals(that: Any): Boolean = that match {
      case m: ListMap[K, V] @unchecked => toList.content == m.toList.content
      case _ => false
    }
  }

  def test(): Unit = {
    val m1 = new ListMap(List((1, true), (2, false)))
    val m2 = new ListMap(List((2, false), (1, true)))
    val m3 = new ListMap(List((1, true), (2, true)))
    assert(m1 == m2)
    assert(m1 != m3)
  }

  def reordered[K, V](a: (K, V), b: (K, V)): Unit = {
    assert(new ListMap(List(a, b)) == new ListMap(List(b, a)))
  }
}
