// Values of unrelated types are compared as values of type `Any`, which is not written in the program
object UnrelatedEquality:
  def intBigInt(x: Int, y: BigInt): Boolean = x == y

  def intChar(x: Int, c: Char): Boolean = x == c

  case class A(x: BigInt)
  case class B(x: BigInt)

  def classes(a: A, b: B): Boolean = a == b

  def typeParam[T](x: T, y: BigInt): Boolean = x == y

  def literal[T](x: T): Boolean = x match
    case 0 => true
    case _ => false

  // `Any` is written here: the error is the one of `Any`
  def any(x: Any, y: BigInt): Boolean = x == y
