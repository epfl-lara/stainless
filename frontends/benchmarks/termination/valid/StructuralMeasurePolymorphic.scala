import stainless.lang._

// Measures of a sort with other type arguments in recursive calls, which are compared by size
object StructuralMeasurePolymorphic {
  sealed abstract class L[T]
  case class N[T]() extends L[T]
  case class C[T](h: T, t: L[T]) extends L[T]

  def f[T](l: L[T]): BigInt = {
    decreases(l)
    l match {
      case C(_, t) => f[Option[T]](N()) + f(t)
      case N() => BigInt(0)
    }
  }

  def g[T](l: L[T], n: BigInt): BigInt = {
    require(n >= 0)
    decreases((l, n))
    l match {
      case C(_, t) if n > 0 => g[T](l, n - 1) + g[Option[T]](N(), n)
      case C(_, t) => g(t, n)
      case N() => BigInt(0)
    }
  }
}
