import stainless.annotation.*
import stainless.io.*
import stainless.lang.*

/** GenC names the definitions that it adds for the classes and the arrays after
 *  them: the constant `tag_Circle` that tells `Circle` apart from the other
 *  classes of its hierarchy, the types `enum_Shape` and `union_Shape` of the
 *  hierarchy, the function `equals_Point` that compares two points and the type
 *  `array_int32` of the arrays of `Int`. Here the program already uses these
 *  names, so GenC must pick other ones (issue #2098). The same holds for the
 *  parameters `lhs` and `rhs` of the equality functions. Before, `size` took
 *  the wrong branch and the C code of the other functions did not compile.
 */
object DatatypeFreshNames:

  sealed abstract class Shape

  case class Circle(r: Int) extends Shape

  case class Square(s: Int) extends Shape

  case class Point(x: Int, y: Int)

  case class rhs(x: Int, y: Int)

  /** A parameter has the name of the tag of a class. */
  def size(tag_Circle: Int, s: Shape): Int = s match
    case Circle(r) => r
    case Square(x) => tag_Circle

  /** A function has the name of the tag of a class. */
  def tag_Square(s: Shape): Int = s match
    case Circle(r) => 0
    case Square(x) => 1

  /** A function has the name of the type of the tags. */
  def enum_Shape(s: Shape): Int = tag_Square(s) + 1

  /** A function has the name of the type of the values of the hierarchy. */
  def union_Shape(s: Shape): Int = enum_Shape(s) + 1

  /** A parameter has the name of an equality function. */
  def same(equals_Point: Int, p: Point, q: Point): Int =
    if p == q then equals_Point else 0

  /** A function has the name of an equality function. */
  def equals_Shape(s: Shape, t: Shape): Int =
    if s == t then 1 else 0

  /** A class has the name of a parameter of the equality functions. */
  def sameRhs(a: rhs, b: rhs): Int =
    if a == b then 1 else 0

  /** A value has the name of the type of an array. */
  def second(): Int =
    val array_int32: Int = 1
    val a: Array[Int] = Array(10, 20, 30)
    a(array_int32)

  @cCode.`export`
  def main(): Unit =
    implicit val state: State = newState
    StdOut.println(size(5, Circle(7))) // Expected: 7
    StdOut.println(size(5, Square(7))) // Expected: 5
    StdOut.println(tag_Square(Square(7))) // Expected: 1
    StdOut.println(enum_Shape(Circle(7))) // Expected: 1
    StdOut.println(union_Shape(Square(7))) // Expected: 3
    StdOut.println(same(5, Point(1, 2), Point(1, 2))) // Expected: 5
    StdOut.println(equals_Shape(Circle(7), Circle(7))) // Expected: 1
    StdOut.println(equals_Shape(Circle(7), Square(7))) // Expected: 0
    StdOut.println(sameRhs(rhs(1, 2), rhs(1, 2))) // Expected: 1
    StdOut.println(second()) // Expected: 20
