object LocalFunctionCapturingLambda {
  sealed trait Shape
  case class Square(side: Int) extends Shape
  case class Circle(radius: Int) extends Shape

  // FunctionClosure binds `square` again, unchecked, in the lifted `make`. The TypeChecker inferred
  // the type of that copy as `Int => Shape`, and checked that it is a subtype of `Int => Square`:
  //   'refinements checks for subtyping' VC for make @11:18: v.isInstanceOf[Square]
  //   => INVALID, counter-example: v: Shape -> Circle(0)
  def shape(n: Int): Shape = {
    val square = (c: Int) => Square(c)
    def make(x: Int): Shape = square(x)
    make(n)
  }
}
