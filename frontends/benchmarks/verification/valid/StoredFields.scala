import stainless.lang._

// Fields of mutable classes whose initialiser reads mutable state are evaluated once, at construction
object StoredFields {
  class C(var x: BigInt) {
    val snap: BigInt = x
    val next: BigInt = snap + 1
    def bump(): Unit = { x += 1 }
  }

  def unchanged(c: C): Unit = {
    val s = c.snap
    c.bump()
    assert(c.snap == s)
    assert(c.next == c.snap + 1)
  }

  def construction(): Unit = {
    val c = new C(3)
    c.x = 5
    assert(c.snap == 3)
    assert(c.next == 4)
  }

  // Constructions in patterns, copies and generic classes
  case class D(var y: BigInt) {
    val twice: BigInt = 2 * y
  }

  def matching(d: D): BigInt = d match {
    case D(y) => y
  }

  def copies(d: D): Unit = {
    d.y = 7
    val e = d.copy()
    assert(e.twice == 14)
  }

  class Cell[T](var v: T) {
    val first: T = v
  }

  def generic(): Unit = {
    val c = new Cell[BigInt](1)
    c.v = 2
    assert(c.first == 1)
  }

  // Through the outer instance of a member class
  class Outer(var n: BigInt) {
    class Inner {
      val seen: BigInt = n
    }
  }

  def outer(o: Outer): Unit = {
    val i = new o.Inner
    assert(i.seen == o.n)
  }
}
