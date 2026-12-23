import stainless.annotation.*
import stainless.collection.*
import stainless.lang.*

object NoEqHierarchyOk:
  // The descendants of a `@noeq` class can be `@noeq` for any reason
  @noeq sealed abstract class Expr
  case class Var(name: BigInt) extends Expr
  case class Num(value: Double) extends Expr
  case class Dyn(value: Any) extends Expr
  @noeq case class Hole(id: BigInt) extends Expr
  case class Add(l: Expr, r: Expr) extends Expr

  // Their fields can be compared, and they can be matched
  def sameName(v1: Var, v2: Var): Boolean = v1.name == v2.name

  def size(e: Expr): BigInt = e match
    case Add(l, r) => size(l) + size(r)
    case _ => 1

  // They can be passed for `@noeq` type parameters
  def first[@noeq @mutable T](x: T, y: T): T = x

  def firstVar(v: Var): Var = first(v, v)

  def firstExpr(e: Expr, v: Var): Expr = first[Expr](e, v)

  // A `@noeq` trait can be extended by classes that are not case classes, and by anonymous classes
  @noeq trait Animal:
    def legs: BigInt

  class Dog extends Animal:
    def legs: BigInt = 4

  def bird: Animal = new Animal:
    def legs: BigInt = 2

  def sameLegs(a1: Animal, a2: Animal): Boolean = a1.legs == a2.legs

  // A class that overrides `equals`, which can be called
  @noeq sealed abstract class Key
  class Name(val n: BigInt) extends Key with EqualsLaws[Name]:
    override def equals(that: Any): Boolean = that match
      case that: Name => n == that.n
      case _ => false

  def sameKey(k1: Name, k2: Name): Boolean = k1.equals(k2)

  // Several `@noeq` parents, and a deeper hierarchy
  @noeq sealed abstract class Resource
  @noeq trait Named
  sealed abstract class Stream extends Resource
  case class File(fd: BigInt) extends Stream with Named

  def fd(f: File): BigInt = f.fd

  // A hierarchy that is not annotated holds equality types only
  sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  case class Rect(w: BigInt, h: BigInt) extends Shape

  def shapes(s1: Shape, s2: Shape): Boolean = s1 == s2

  def circles(c1: Circle, c2: Circle): Boolean = c1 == c2

  def shapeList(s: Shape): List[Shape] = List(s)

  def shapeSet(c: Circle): Set[Shape] = Set(c)
