import stainless.lang._
import stainless.annotation._

object LawTraitAsType {
  @lawTrait
  trait Refl[A] {
    @law
    def lawRefl(a: A): Boolean = a == a
  }

  case class C(x: BigInt) extends Refl[C]

  def use(r: Refl[C]): Boolean = true
}
