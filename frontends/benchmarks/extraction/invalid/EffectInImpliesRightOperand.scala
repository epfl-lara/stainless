import stainless.lang._

// The right operand of `==>` cannot have effects (see EffectInAndRightOperand).
object EffectInImpliesRightOperand {
  case class Box(var v: BigInt)

  def set(b: Box): Boolean = { b.v = 1; true }

  def f(b: Box, c: Boolean): Boolean = c ==> set(b)
}
