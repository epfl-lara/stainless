import stainless.lang.*

object PartialEvalDivisionByZero {
  def f(d: BigInt): Boolean = partialEval {
    // The equality simplifies to true before Stainless adds the division checks.
    // Without partialEval, verification reports a division by zero at d == 0.
    BigInt(1) / d == BigInt(1) / d
  }.ensuring(res => res)
}
