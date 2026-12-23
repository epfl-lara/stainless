import stainless.lang._

// An `equals` defined in a sealed parent is inherited by its subclasses, which are not case classes
object CustomEquality10 {
  sealed abstract class Money extends EqualsLaws[Money] {
    def cents: BigInt

    override def equals(that: Any): Boolean = that match {
      case m: Money => cents == m.cents
      case _ => false
    }
  }
  class Cents(val c: BigInt) extends Money {
    def cents: BigInt = c
  }
  class Dollars(val d: BigInt) extends Money {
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
