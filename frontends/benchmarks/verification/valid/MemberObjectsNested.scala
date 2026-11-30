import stainless.lang._
import stainless.annotation._

// Classes and objects defined in objects that are defined in a trait
object MemberObjectsNested {
  trait Paths {
    sealed abstract class Expr
    case class Lit(v: BigInt) extends Expr

    object Path {
      sealed abstract class Element
      case class Condition(e: Expr) extends Element
      case class Bound(v: BigInt) extends Element

      val empty: Element = Bound(0)

      object Conditions {
        def unapply(el: Element): Option[Expr] = el match {
          case Condition(e) => Some(e)
          case _ => None()
        }
      }
    }

    final def isCondition(el: Path.Element): Boolean = el match {
      case Path.Conditions(_) => true
      case _ => false
    }
  }

  case object paths extends Paths

  def test(p: Paths): Unit = {
    assert(p.isCondition(p.Path.Condition(p.Lit(1))))
    assert(!p.isCondition(p.Path.empty))
    assert(p.Path.empty == p.Path.Bound(0))
  }

  def elements(p: Paths, el: p.Path.Element): BigInt = el match {
    case p.Path.Condition(p.Lit(v)) => v
    case p.Path.Bound(v) => v
  }
}
