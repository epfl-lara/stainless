// The right operand of `&&` cannot have effects, also through a local function: ImperativeCodeElimination
// eliminates each operand in its own scope, so its updates would not reach the code after `&&`.
object EffectInAndRightOperand {
  def f(c: Boolean): BigInt = {
    var x: BigInt = 0
    def set(): Boolean = { x = 1; true }
    if (c && set()) x else 0
  }
}
