import stainless.lang._
import stainless.annotation._

object DanglingElementsSharingValue {
  final case class Fixed[V](var values: Array[V], var size: Int) {
    def update(key: Int, v: V): Unit = {
      require(values.length > 0)
      val index = if (key >= 0) key % values.length else 0
      values(index) = v
      size += 1
    }
  }

  def fresh[V: scala.reflect.ClassTag](n: Int, default: V): Fixed[V] = {
    require(n > 0)
    Fixed(Array.fill(n)(default), 0)
  }

  final case class Long[V: scala.reflect.ClassTag](var underlying: Fixed[V], default: V) {
    def repack(): Unit = {
      require(underlying.values.length > 0)
      val newMap = fresh(underlying.values.length * 2 + 1, default)
      newMap.update(0, underlying.values(0))
      underlying = newMap
    }

    def update(key: Int, v: V): Unit = {
      require(underlying.values.length > 0)
      if (underlying.size > 10) {
        repack()
      }
      underlying.update(key, v)
    }
  }

  final case class Hash[V: scala.reflect.ClassTag](underlying: Cell[Long[V]]) {
    def update(key: Int, v: V): Unit = {
      require(underlying.v.underlying.values.length > 0)
      underlying.v.update(key, v)
    }
  }

  @ghost
  def lemma[V: scala.reflect.ClassTag](hm: Hash[V], k: Int, v: V): Unit = {
    require(hm.underlying.v.underlying.values.length > 0)
    val snap = snapshot(hm)
    snap.update(k, v)
    ()
  }
}
