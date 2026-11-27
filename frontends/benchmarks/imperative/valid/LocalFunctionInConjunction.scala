import stainless.lang._

object LocalFunctionInConjunction {
  def and(c: Boolean): BigInt = {
    var x: BigInt = 0
    def get: BigInt = x
    if (get == 0 && c) x = 1
    x
  }.ensuring(res => res == (if (c) BigInt(1) else BigInt(0)))

  def or(c: Boolean): BigInt = {
    var x: BigInt = 0
    def get: BigInt = x
    if (c || get == 1) x = 1
    x
  }.ensuring(res => res == (if (c) BigInt(1) else BigInt(0)))

  def implies(c: Boolean): BigInt = {
    var x: BigInt = 0
    def get: BigInt = x
    if (c ==> (get == 1)) x = 1
    x
  }.ensuring(res => res == (if (c) BigInt(0) else BigInt(1)))
}
