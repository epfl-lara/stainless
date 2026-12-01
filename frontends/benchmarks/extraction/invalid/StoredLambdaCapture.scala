import stainless.lang._
object StoredLambdaCapture {
  case class A(var m: BigInt)
  case class Holder(var f: BigInt => BigInt)
  def store(h: Holder, a: A): Unit = {
    h.f = x => a.m
  }
  def t(h: Holder, a: A): Unit = {
    store(h, a)
    val m0 = a.m
    a.m = a.m + 1
    assert(h.f(0) == m0) // false in Scala
  }
}
