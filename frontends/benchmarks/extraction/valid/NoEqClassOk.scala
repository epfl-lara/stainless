import stainless.annotation.*
import stainless.lang.*

object NoEqClassOk:
  @noeq case class Handle(id: BigInt)

  // A `@noeq` class can have an invariant
  @noeq case class Positive(x: BigInt):
    require(x > 0)

  def positive(p: Positive): BigInt = p.x

  // The fields of a `@noeq` class can be compared
  def sameId(h1: Handle, h2: Handle): Boolean = h1.id == h2.id

  // A `@noeq` class can be passed for a `@noeq` type parameter
  def first[@noeq T](x: T, y: T): T = x

  def firstHandle(h: Handle): Handle = first(h, Handle(0))

  case class Wrapper[@noeq T](t: T)

  def wrap(h: Handle): Wrapper[Handle] = Wrapper(h)

  // The descendants of a `@noeq` class are `@noeq` as well, and their fields can be compared
  @noeq sealed abstract class Resource
  case class File(fd: BigInt) extends Resource
  case class Socket(port: BigInt) extends Resource

  def files(f1: File, f2: File): Boolean = f1.fd == f2.fd

  def asResource(f: File): Resource = f

  def kind(r: Resource): BigInt = r match
    case File(_) => 0
    case Socket(_) => 1
