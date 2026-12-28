import stainless.lang._
import stainless.annotation._

object GhostTraitAsBound {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  def use[X <: Refl[C]](x: X): Boolean = true
}
