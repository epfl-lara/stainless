object LocalFunctionAfterBlock {
  // `outer` calls `inner` through `r`, and was given the variables of `inner`, including `y`, which
  // is out of scope after the block:
  //   Variable y 0 is not defined in context:
  //   Kind: precond. (argument types: call outer(y, r))
  def f(): BigInt = {
    val r = {
      val y = BigInt(1)
      def inner(): BigInt = y
      inner()
    }
    def outer(): BigInt = r
    outer()
  }.ensuring(_ == 1)
}
