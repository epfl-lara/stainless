import stainless.annotation._
import stainless.lang._
import stainless.lang.StaticChecks._

// `sameAs(f(args))` compares the results, and the final states of the mutable arguments, with `==`
object SameAsNoEq {
  @noeq case class Handle(var v: BigInt)
  // Not a case class, so a `@noeq` type
  class Cell(var v: BigInt)
  case class Box(var v: BigInt)

  def bump(h: Handle): BigInt = { h.v += 1; h.v }
  def bumpCell(c: Cell): BigInt = { c.v += 1; c.v }
  def bumpAny[@mutable @noeq T](t: T, b: Box): BigInt = { b.v += 1; b.v }
  def make(x: BigInt): Handle = Handle(x)
  def fill(a: Array[BigInt]): BigInt = { require(a.length > 0); a(0) = 0; a(0) }
  // Holds an array, so a `@noeq` type
  case class Buffer(var data: Array[BigInt])
  def clear(b: Buffer): BigInt = { b.data = Array(BigInt(0)); 0 }

  def annotated(h: Handle): BigInt = {
    h.v += 1
    h.v
  }.ensuring(sameAs(bump(h)))

  def plainClass(c: Cell): BigInt = {
    c.v += 1
    c.v
  }.ensuring(sameAs(bumpCell(c)))

  def typeParameter[@mutable @noeq T](t: T, b: Box): BigInt = {
    b.v += 1
    b.v
  }.ensuring(sameAs(bumpAny(t, b)))

  def array(a: Array[BigInt]): BigInt = {
    require(a.length > 0)
    a(0) = 0
    a(0)
  }.ensuring(sameAs(fill(a)))

  def arrayField(b: Buffer): BigInt = {
    b.data = Array(BigInt(0))
    BigInt(0)
  }.ensuring(sameAs(clear(b)))

  def result(x: BigInt): Handle = {
    Handle(x)
  }.ensuring(sameAs(make(x)))
}
