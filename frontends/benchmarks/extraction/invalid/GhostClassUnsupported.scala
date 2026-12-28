import stainless.lang._
import stainless.annotation._

// Only a trait can be ghost
object GhostClassUnsupported {
  @ghost
  case class Witness(x: BigInt)

  @ghost
  sealed abstract class Evidence

  @ghost
  case class Direct(n: BigInt) extends Evidence

  @ghost
  def use(w: Witness): BigInt = w.x
}
