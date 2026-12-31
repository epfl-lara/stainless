import stainless.lang._
import stainless.annotation._

object GhostTraitInstanceOf {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  def use(a: Any): Boolean = a match {
    case r: Refl[?] => true
    case _ => false
  }
}
