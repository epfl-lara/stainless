import stainless.lang._
import stainless.annotation._

// Fields of mutable classes with type parameters, with and without @mutable
object MutableTypeParameterFields {
  def size[@mutable U](u: U): BigInt = 0

  class Box[@mutable T](val t: T, val k: BigInt, var count: BigInt) {
    // Reads a `var`, so it is evaluated once, at construction
    val initial: BigInt = count

    object O {
      // Reads no mutable state, as `size` doesn't read its argument
      val n: BigInt = size(t) + k
    }
  }

  def fields[@mutable T](b: Box[T]): Unit = {
    assert(b.O.n == b.k)
  }

  def construction[@mutable T](t: T): Unit = {
    val b = new Box(t, 1, 2)
    b.count += 1
    assert(b.initial == 2)
  }

  // Values of a type parameter without @mutable are immutable, so their equality reads no mutable state
  class Pair[T](var x: BigInt, val p: T, val q: T) {
    val same: Boolean = p == q

    object O {
      val first: T = p
      val alsoSame: Boolean = p == q
    }
  }

  def plain[T](pair: Pair[T]): Unit = {
    pair.x += 1
    assert(pair.same == (pair.p == pair.q))
    assert(pair.O.first == pair.p)
    assert(pair.O.alsoSame == pair.same)
  }

  // Applying a function value to immutable arguments reads no mutable state
  class Measured[T](var x: BigInt, val p: T, val measure: T => BigInt) {
    object O {
      val size: BigInt = measure(p)
    }
  }

  def measured[T](m: Measured[T]): Unit = {
    m.x += 1
    assert(m.O.size == m.measure(m.p))
  }
}
