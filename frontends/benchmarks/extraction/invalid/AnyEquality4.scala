import stainless.lang.*

object AnyEquality4:
  def set(s: Set[Any]): Boolean = s.contains(1)

  def map(m: Map[Any, BigInt]): BigInt = m(1)

  def literal(x: Any): Boolean = x match
    case 5 => true
    case _ => false

  def setLiteral(): Boolean = Set[Any](1).contains(1L)

  def mapLiteral(): Boolean = Map[Any, Int](1 -> 2).contains(1L)
