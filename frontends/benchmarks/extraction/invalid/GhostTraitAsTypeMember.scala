import stainless.lang._
import stainless.annotation._

object GhostTraitAsTypeMember {
  @ghost
  trait Refl[A] {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C]

  abstract class P {
    type X <: Refl[C]
  }

  def use(p: P): Boolean = true
}
