import stainless.lang._
import stainless.annotation._

object GhostTraitMembers {
  @ghost
  trait WithField[A] {
    val size: BigInt = 0

    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  case class C(x: BigInt) extends WithField[C]

  def use(c: C): Boolean = c.x == c.x
}
