// The left operand of `&&` cannot have effects either, although it is always evaluated: it is also
// eliminated in its own scope (see EffectInAndRightOperand).
object EffectInAndLeftOperand {
  def f(c: Boolean): BigInt = {
    var x: BigInt = 0
    def set(): Boolean = { x = 1; true }
    if (set() && c) x else 0
  }
}
