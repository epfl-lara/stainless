object LocalFunctionInConjunctionWrong {
  def f(c: Boolean): BigInt = {
    var x: BigInt = 0
    def get: BigInt = x
    if (get == 0 && c) x = 1
    x
  }.ensuring(_ == 0)
}
