import stainless.lang._

// An `equals` defined in a sealed parent is inherited by its case classes:
// Scala does not synthesize one for them
object CustomEquality10 {
  sealed abstract class Money {
    def cents: BigInt

    override def equals(that: Any): Boolean = that match {
      case m: Money => cents == m.cents
      case _ => false
    }
  }
  case class Cents(c: BigInt) extends Money {
    def cents: BigInt = c
  }
  case class Dollars(d: BigInt) extends Money {
    def cents: BigInt = d * 100
  }

  def test(): Unit = {
    assert(Dollars(1) == Cents(100))
    assert(Dollars(1) != Cents(1))
    val a: Money = Dollars(2)
    val b: Money = Cents(200)
    assert(a == b)
    assert(b == a)
  }
}
