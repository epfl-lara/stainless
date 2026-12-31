import stainless.annotation.*
import stainless.collection.*
import stainless.lang.*

// `@noeq` is inherited, and does not travel up the hierarchy: a `@noeq` class cannot extend a class that is not
// `@noeq`, as the values of the parent can be compared and may be instances of the class
object NoEqHierarchy:
  // A class annotated `@noeq`
  sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  @noeq case class Opaque(id: BigInt) extends Shape

  // A class with a field of a `@noeq` type
  sealed abstract class Expr
  case class Var(name: BigInt) extends Expr
  case class Num(value: Double) extends Expr
  case class Dyn(value: Any) extends Expr

  // A class that is not a case class, and an anonymous class
  trait Animal:
    def legs: BigInt

  class Dog extends Animal:
    def legs: BigInt = 4

  def bird: Animal = new Animal:
    def legs: BigInt = 2

  // A class that overrides `equals`
  sealed abstract class Key
  class Name(val n: BigInt) extends Key with EqualsLaws[Name]:
    override def equals(that: Any): Boolean = true

  // All the parents must be `@noeq`, not only the first one
  @noeq sealed abstract class Resource
  trait Named
  case class File(fd: BigInt) extends Resource with Named

  // Only the direct parents are reported
  sealed abstract class Top
  sealed abstract class Middle extends Top
  @noeq case class Bottom(x: BigInt) extends Middle

  // The descendants of a `@noeq` class are `@noeq`, however deep
  @noeq sealed abstract class Handle
  sealed abstract class Stream extends Handle
  case class Socket(port: BigInt) extends Stream

  def sockets(s1: Socket, s2: Socket): Boolean = s1 == s2

  def streams(s1: Stream, s2: Stream): Boolean = s1 == s2

  def socketList(s: Socket): List[Socket] = List(s)

  def socketSet(s: Socket): Set[Socket] = Set(s)

  // Also when they hold such a descendant
  case class Connection(s: Socket)

  def connections(c1: Connection, c2: Connection): Boolean = c1 == c2
