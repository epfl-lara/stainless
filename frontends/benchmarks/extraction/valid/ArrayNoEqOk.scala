import stainless.lang.*
import stainless.annotation.*

object ArrayNoEqOk:
  case class Buffer(data: Array[Int], size: Int)

  // The fields of a class holding an array can be compared, except the array itself
  def sameSize(b1: Buffer, b2: Buffer): Boolean = b1.size == b2.size

  def sameFirst(b1: Buffer, b2: Buffer): Boolean =
    require(b1.data.length > 0 && b2.data.length > 0)
    b1.data(0) == b2.data(0)

  // A class holding an array can instantiate a @noeq type parameter
  case class Box[@mutable @noeq T](v: T)

  def box(b: Buffer): Box[Buffer] = Box(b)

  def first[@mutable @noeq T](x: T, y: T): T = x

  def firstBuffer(b: Buffer): Buffer = first(b, b)

  def cell(b: Buffer): Cell[Buffer] = Cell(b)

  // The fields of the descendants of a `@noeq` class can be compared, whether or not they hold an array
  @noeq sealed abstract class Store
  case class ArrayStore(a: Array[Int]) extends Store
  case class EmptyStore(id: BigInt) extends Store

  def empties(e1: EmptyStore, e2: EmptyStore): Boolean = e1.id == e2.id

  def isEmpty(s: Store): Boolean = s match
    case EmptyStore(_) => true
    case ArrayStore(_) => false
