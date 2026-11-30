import stainless.lang._

object RequireWitness1 {
  def f(x: BigInt): BigInt = {
    require(x >= 0)
    requireWitness(f(2))
    2 * x
  }.ensuring(res => res == x * 2)
}
