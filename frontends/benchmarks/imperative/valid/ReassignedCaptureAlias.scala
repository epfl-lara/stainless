import stainless.lang._

object ReassignedCaptureAlias {
  case class Box(var value: BigInt)

  def capture(c: Box): BigInt = {
    def loop(n: BigInt): BigInt = {
      require(n >= 0)
      decreases(n)

      var y = c
      y = Box(n)

      if (n == 0) y.value else loop(n - 1)
    }

    loop(2)
  }
}
