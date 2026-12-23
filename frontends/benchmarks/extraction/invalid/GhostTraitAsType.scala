import stainless.lang._
import stainless.annotation._

object GhostTraitAsType {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  @ghost
  def use(r: Refl[C]): Boolean = true
}
