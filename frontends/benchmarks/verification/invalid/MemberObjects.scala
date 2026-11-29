import stainless.lang._

object MemberObjects {
  trait Trees {
    sealed abstract class Expr
    case class Lit(v: BigInt) extends Expr
    case object Zero extends Expr
    object Ops {
      def one: Expr = Lit(1)
    }
  }

  // The objects of two instances may be different
  def sameZeros(t1: Trees, t2: Trees): Unit = {
    assert(t1.Zero == t2.Zero)
  }

  def sameOps(t1: Trees, t2: Trees): Unit = {
    assert(t1.Ops.one == t2.Ops.one)
  }

  class Box(val n: BigInt) {
    object Get {
      def value: BigInt = n
    }
  }

  // Structurally equal instances with different identities have different objects
  def boxes: Unit = {
    val b1 = new Box(1)
    val b2 = new Box(1)
    assert(b1.Get == b2.Get)
  }

  trait Paths {
    object Path {
      sealed abstract class Element
      case class Bound(v: BigInt) extends Element
    }
  }

  // Classes nested in the objects of two instances are different
  def bounds(p1: Paths, p2: Paths): Unit = {
    assert(p1.Path.Bound(0) == p2.Path.Bound(0))
  }
}
