import stainless.lang._
import stainless.annotation._

object LawTraitMembers {
  @lawTrait
  trait WithMethod[A] {
    @law
    def lawRefl(a: A): Boolean = a == a

    def helper(a: A): Boolean = true
  }

  case class C(x: BigInt) extends WithMethod[C]
}
