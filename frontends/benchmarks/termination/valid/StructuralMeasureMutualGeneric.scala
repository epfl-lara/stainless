import stainless.lang._

// The measures of mutually recursive functions have the type parameters of their own function
object StructuralMeasureMutualGeneric {
  sealed abstract class Conc[T]
  case class Empty[T]() extends Conc[T]
  case class Single[T](x: T) extends Conc[T]
  case class CC[T](l: Conc[T], r: Conc[T]) extends Conc[T]

  def valid[T](c: Conc[T]): Boolean = {
    decreases((c, BigInt(0)))
    c match {
      case CC(l, r) => balanced(l) && balanced(r)
      case _ => true
    }
  }

  def balanced[U](c: Conc[U]): Boolean = {
    decreases((c, BigInt(1)))
    valid(c)
  }
}
