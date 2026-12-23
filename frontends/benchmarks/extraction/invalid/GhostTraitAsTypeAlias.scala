import stainless.lang._
import stainless.annotation._

object GhostTraitAsTypeAlias {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  type R = Refl[C]

  @ghost
  def use(r: R): Boolean = true
}
