import stainless.lang._

// The left operand of `==>` cannot have effects (see EffectInAndLeftOperand).
object EffectInImpliesLeftOperand {
  case class Box(var v: BigInt)

  def set(b: Box): Boolean = { b.v = 1; true }

  def f(b: Box, c: Boolean): Boolean = set(b) ==> c
}
