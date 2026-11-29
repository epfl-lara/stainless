import stainless.lang._
import stainless.annotation._

// Companions and extractors defined in a trait: default arguments, recursive extractors, and extractors
// whose result depends on the enclosing instance
object MemberObjectsExtractors {
  trait Exprs {
    sealed abstract class Expr
    case class Var(id: BigInt, name: String) extends Expr
    case class And(l: Expr, r: Expr) extends Expr
    case class Not(e: Expr) extends Expr

    // A companion with default arguments
    object Var {
      def fresh(id: BigInt, name: String = "x"): Var = Var(id, name)
    }

    // Default arguments of constructors, with and without a companion written by the user
    case class Options(indent: BigInt = 0, unique: Boolean = false)
    object Options {
      def unique: Options = Options(unique = true)
    }
    case class Pos(line: BigInt = 1)
    final def start: Pos = Pos()

    // A recursive extractor
    object Conjuncts {
      def unapply(e: Expr): Option[BigInt] = {
        decreases(e)
        e match {
          case And(Conjuncts(l), Conjuncts(r)) => Some(l + r)
          case _ => Some(BigInt(1))
        }
      }.ensuring(_.isDefined)
    }

    // An extractor whose result depends on the enclosing instance
    object Negated {
      def unapply(e: Expr): Option[Expr] = e match {
        case Not(e2) => Some(e2)
        case _ => None()
      }
    }

    object Neg {
      def apply(e: Expr): Expr = e match {
        case Not(e2) => e2
        case _ => Not(e)
      }
    }

    final def conjuncts(e: Expr): BigInt = e match {
      case Conjuncts(n) => n
    }

    final def positive(e: Expr): Expr = e match {
      case Negated(Negated(e2)) => positive(e2)
      case _ => e
    }
  }

  case object exprs extends Exprs

  def test(t: Exprs): Unit = {
    val x = t.Var.fresh(1)
    assert(x.name == "x")
    val y = t.Var.fresh(2, "y")
    assert(t.conjuncts(t.And(x, t.And(y, x))) == 3)
    assert(t.Neg(t.Neg(x)) == x)
    assert(t.positive(t.Not(t.Not(y))) == y)
    assert(t.Options().indent == 0)
    assert(t.Options.unique.unique)
    assert(t.start.line == 1 && t.Pos(2).line == 2)
  }
}
