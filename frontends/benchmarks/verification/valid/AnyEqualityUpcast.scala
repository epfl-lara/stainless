import stainless.lang.*

// From the table of https://github.com/epfl-lara/stainless/issues/1821: a case class compared with itself
// seen at a parent type is equal to it, for Stainless and on the JVM
object AnyEqualityUpcast:
  sealed abstract class D1
  case class C1(x: Int) extends D1

  def upcast(): Unit =
    assert(((C1(1): D1) == (C1(1): C1)) == true)
