import stainless.lang._
import stainless.annotation._

// The law of a law trait is checked in the class that extends it, also when the class overrides it
object LawTrait {
  @lawTrait
  trait Positive[A] {
    @law
    def lawPositive(a: A, f: A => BigInt): Boolean = f(a) > 0
  }

  class Meters(val m: BigInt) extends Positive[Meters] {
    override def lawPositive(a: Meters, f: Meters => BigInt): Boolean = true
  }
}
