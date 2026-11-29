import stainless.lang._

object FieldInitializers {
  // Fields of a mutable class may read its immutable fields and its previous fields
  class C(var x: BigInt, val y: BigInt) {
    val twice: BigInt = y * 2
    lazy val thrice: BigInt = twice + y
    // Methods that don't read mutable fields are fine too
    final def next: BigInt = y + 1
    val after: BigInt = next
    def update(): Unit = { x += 1 }
  }

  def mutable(c: C): Unit = {
    val t = c.twice
    c.update()
    assert(c.twice == t)
    assert(c.thrice == 3 * c.y)
    assert(c.after == c.y + 1)
  }

  // Fields of an immutable class may read anything
  case class D(n: BigInt) {
    def get: BigInt = n
    val twice: BigInt = get * 2
  }

  def immutable(d: D): Unit = {
    assert(d.twice == 2 * d.n)
  }
}
