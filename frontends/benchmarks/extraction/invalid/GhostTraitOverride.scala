import stainless.lang._
import stainless.annotation._

object GhostTraitOverride {
  @ghost
  trait Refl[A] {
    def lemmaRefl(a: A): {u: Unit with a == a} = ()
  }

  // The override of a method of a ghost trait has to be ghost
  case class C(x: BigInt) extends Refl[C] {
    override def lemmaRefl(a: C): {u: Unit with a == a} = ()
  }

  def use(c: C): Boolean = c.x == c.x
}
