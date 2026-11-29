import stainless.lang.*
import stainless.annotation.{partialEval => pe}

object PartialEvalRecursiveGuard {
  @pe
  def f(n: BigInt): Boolean = {
    require(n >= 0)
    decreases(n)
    if (n == 0) true else if (f(n - 1)) f(n - 1) else false
  }

  // The productivity check simplifies the recursive guard before blocking f
  // or decrementing the unfolding counter. With symbolic n it overflows the stack.
  // Removing @pe makes this program verify.
  def caller(n: BigInt): Boolean = {
    require(n >= 0)
    f(n)
  }
}
