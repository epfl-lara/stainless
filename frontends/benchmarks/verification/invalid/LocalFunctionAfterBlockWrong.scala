object LocalFunctionAfterBlockWrong {
  def f(): BigInt = {
    val r = {
      val y = BigInt(1)
      def inner(): BigInt = y
      inner()
    }
    def outer(): BigInt = r
    outer()
  }.ensuring(_ == 2)
}
