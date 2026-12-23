import stainless.lang._
import stainless.annotation._

object GhostTraitParent {
  trait Named {
    def name: BigInt
  }

  @ghost
  trait Refl[A] extends Named {
    @ghost
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends Refl[C] {
    def name: BigInt = x
  }
}
