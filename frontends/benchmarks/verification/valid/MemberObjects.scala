import stainless.lang._
import stainless.annotation._

// Objects defined in classes and traits: companions, extractors and constants of a cake
object MemberObjects {
  trait Trees {
    sealed abstract class Expr
    case class Lit(v: BigInt) extends Expr
    case class Add(l: Expr, r: Expr) extends Expr
    case object Zero extends Expr

    // A companion of a member case class
    object Lit {
      def one: Lit = Lit(1)
    }

    // An extractor
    object IsLit {
      def unapply(e: Expr): Option[BigInt] = e match {
        case Lit(v) => Some(v)
        case Zero => Some(BigInt(0))
        case _ => None()
      }
    }

    // A plain object with a value and methods that use the enclosing instance
    object Ops {
      val two: Expr = Add(Lit.one, Lit.one)
      def double(e: Expr): Expr = Add(e, e)
      def isTwo(e: Expr): Boolean = e == two
    }

    final def eval(e: Expr): BigInt = {
      decreases(e)
      e match {
        case Zero => BigInt(0)
        case Lit(v) => v
        case Add(l, r) => eval(l) + eval(r)
      }
    }

    final def evalTwo: Unit = {
      assert(eval(Ops.two) == 2)
      assert(Ops.isTwo(Ops.double(Lit.one)))
    }
  }

  case object trees extends Trees
  case object others extends Trees

  def zeros(t: Trees): Unit = {
    assert(t.Zero == t.Zero)
    assert(t.eval(t.Zero) == 0)
    assert(t.eval(t.Ops.double(t.Lit(3))) == 6)
  }

  def extract(t: Trees, e: t.Expr): BigInt = e match {
    case t.IsLit(v) => v
    case t.Zero => BigInt(-1)
    case _ => BigInt(-2)
  }

  def extracted(t: Trees): Unit = {
    assert(extract(t, t.Lit(3)) == 3)
    assert(extract(t, t.Zero) == 0)
  }

  // Objects selected on the paths of a transformer
  trait Transformer {
    val s: Trees
    val t: Trees

    final def transform(e: s.Expr): t.Expr = {
      decreases(e)
      e match {
        case s.Zero => t.Zero
        case s.Lit(v) => t.Lit(v)
        case s.Add(l, r) if l == r => t.Ops.double(transform(l))
        case s.Add(l, r) => t.Add(transform(l), transform(r))
      }
    }.ensuring(res => t.eval(res) == s.eval(e))
  }

  // The objects of different instances are different
  def distinct: Unit = {
    assert(trees.Zero != others.Zero)
    assert(trees.Ops.two != others.Ops.two)
  }
}
