import stainless.annotation.*

// An equality type can be passed for a `@noeq` type parameter: `@noeq` only drops the right to compare
// with `==`, so any type `T` can be used where a `@noeq T` is expected
object NoEqSubtype:
  trait Normal
  case class X() extends Normal
  case class A[@noeq T](t: T)
  case class B[T](t: T)

  def f() =
    val x = X()
    val a = A[Normal](x)

  // `Normal` has equality: its only descendant is a case class
  def g() =
    val x = X()
    val ax = A[X](x)
    val b = B[Normal](x)

  // An equality type parameter can be passed for a `@noeq` one
  def wrap[T](t: T): A[T] = A[T](t)

  def wrapNormal(x: X): A[Normal] = wrap[Normal](x)

  def first[@noeq T](x: T, y: T): T = x

  def viaEq[T](x: T, y: T): T = first[T](x, y)

  def normals(x: X): Normal = viaEq[Normal](x, X())
