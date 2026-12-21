import stainless.lang._

// A generic class with a custom equality, used in generic code
object CustomEquality13 {
  class Entry[K, V](val key: K, val value: V) extends EqualsLaws[Entry[K, V]] {
    override def equals(that: Any): Boolean = that match {
      case e: Entry[K, V] @unchecked => key == e.key
      case _ => false
    }
  }

  def test(): Unit = {
    assert(Entry(1, true) == Entry(1, false))
    assert(Entry(1, true) != Entry(2, true))
  }

  def sameKey[K, V](a: Entry[K, V], b: Entry[K, V]): Unit = {
    require(a.key == b.key)
    assert(a == b)
  }

  def update[K, V](e: Entry[K, V], v: V): Entry[K, V] = {
    Entry(e.key, v)
  }.ensuring(_ == e)
}
