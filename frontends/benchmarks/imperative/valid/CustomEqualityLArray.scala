import stainless.lang.{ghost => ghostExpr, *}
import stainless.collection.*
import stainless.lang.StaticChecks.*

// `==` on `LArray` calls its `equals`. It is `@extern`, so only its postcondition is known:
// `LArray.lemmaEquals` relates it to the equality of the lists.
object CustomEqualityLArray {
  def same[T](a: LArray[T], b: LArray[T]): Unit = {
    require(a.toList() == b.toList())
    ghostExpr(LArray.lemmaEquals(a, b))
    assert(a == b)
  }

  def different[T](a: LArray[T], b: LArray[T]): Unit = {
    require(a.toList() != b.toList())
    ghostExpr(LArray.lemmaEquals(a, b))
    assert(a != b)
  }

  def updated(a: LArray[BigInt], b: LArray[BigInt]): Unit = {
    require(a.toList() == b.toList())
    require(a.size > 0)
    val v = a(BigInt(0))
    a(BigInt(0)) = v + 1
    ghostExpr(LArray.lemmaEquals(a, b))
    assert(a != b)
  }
}
