import stainless.lang._

// Two open traits give the program two placeholder hierarchies. As no class
// of either is ever tested from outside its own hierarchy, both should be
// specialized to ADT sorts. Otherwise the generic `Hashable` erases its type
// argument and boxes `Regex` into the object sort, where `Regex` isn't
// strictly positive in `C` (through the function in `Ord`).
object OpenGenericHierarchies {
  trait Hashable[K] { def hash(k: K): BigInt }
  trait Value

  case class Ord[C](lteq: (C, C) => Boolean)
  sealed abstract class Regex[C]
  case class Range[C](from: C, to: C, ord: Ord[C]) extends Regex[C]
  case class Union[C](l: Regex[C], r: Regex[C]) extends Regex[C]
  case class Empty[C]() extends Regex[C]

  def hashOf[C](h: Hashable[Regex[C]], r: Regex[C]): BigInt = h.hash(r)

  def sameHash[C](h: Hashable[Regex[C]], r: Regex[C]): Unit = {
    assert(hashOf(h, r) == h.hash(r))
  }

  def isEmpty(v: Value, r: Regex[BigInt]): Boolean = r match {
    case Empty() => true
    case _ => false
  }
}
