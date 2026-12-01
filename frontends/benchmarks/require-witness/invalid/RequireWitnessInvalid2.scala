import stainless.lang._

object RequireWitnessInvalid2 {
  // The second precondition does not hold for the arguments of the witness
  def f(x: BigInt, y: BigInt): BigInt = {
    require(x >= 0)
    require(y > x)
    requireWitness({
      val a = BigInt(3)
      f(a, a)
    })
    y - x
  }.ensuring(res => res > 0)
}
