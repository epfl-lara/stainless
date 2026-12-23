import stainless.lang._
import stainless.annotation._

// The methods of a ghost trait are checked in the class that extends it, also when the class overrides them
object GhostTrait {
  @ghost
  trait Positive[A] {
    @ghost
    def lemmaPositive(a: A, f: A => BigInt): {u: Unit with f(a) > 0} = ()

    @ghost
    def positive(a: A): BigInt = {
      AbstractMethodBody[BigInt]()
    }.ensuring(_ > 0)
  }

  // The method of the trait does not hold
  case class Meters(m: BigInt) extends Positive[Meters] {
    @ghost
    override def positive(a: Meters): BigInt = 1
  }

  // The override does not have the contract of the trait
  case class Feet(f: BigInt) extends Positive[Feet] {
    @ghost
    override def positive(a: Feet): BigInt = a.f
  }
}
