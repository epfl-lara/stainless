import stainless.lang.*
import stainless.annotation.{partialEval => pe}

object PartialEvalSpecBinding {
  @pe
  def inc(n: BigInt): BigInt = {
    val k = n + 1
    require(k > 0)
    k
  }

  // k is in scope in inc's precondition and body. Inlining retains the
  // binding in the precondition but leaves a free k in the resulting body.
  // Removing @pe makes this program verify.
  def caller: BigInt = inc(BigInt(5)).ensuring(_ == 6)
}
