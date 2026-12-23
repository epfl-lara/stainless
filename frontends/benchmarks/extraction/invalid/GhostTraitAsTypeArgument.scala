import stainless.lang._
import stainless.annotation._

object GhostTraitAsTypeArgument {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  abstract class P[X]
  case class Q() extends P[Refl[C]]

  def use(q: Q): Boolean = true
}
