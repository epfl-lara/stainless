import stainless.io.State

object EffectfulVal {

  import stainless.util.Random

  case class Test(state: State) {
    val rand = Random.nextBigInt(state)
  }

  // The initialiser of `rand` is evaluated here, as `Test` is mutable
  def test(state: State): BigInt = Test(state).rand

}
