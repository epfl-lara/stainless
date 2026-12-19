import stainless.lang.*

object Sum {
  def sum(n: BigInt): BigInt = {
    require(n >= 0)
    if (n <= 0) BigInt(0)
    else n + sum(n - 1)
  }.ensuring(r => r >= n)

  def testSum(): BigInt = sum(5)
}
