object LocalFunctionCapturingLambdaWrong {
  sealed trait Shape
  case class Square(side: Int) extends Shape
  case class Circle(radius: Int) extends Shape

  // The lambda is checked where it is defined, in `shape`, and not again in the lifted `make`
  def shape(n: Int): Shape = {
    val square = (c: Int) => { assert(c > 0); Square(c) }
    def make(x: Int): Shape = square(x)
    make(n)
  }
}
