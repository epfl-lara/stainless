import stainless.lang._
import stainless.collection._
object NonEscapingMutableCapture {
  case class A(var m: BigInt)
  // Reads mutable state, but the lambda doesn't outlive `sumWith`
  def sumWith(a: A, l: List[BigInt]): BigInt = {
    l.map(x => x + a.m).foldLeft(BigInt(0))(_ + _)
  }
  def t(a: A): Unit = {
    a.m = 1
    assert(sumWith(a, List(1, 2)) == 5)
  }
}
