import stainless.lang._

object QuotientLoop {
  case class Tagged(value: BigInt, tag: BigInt) extends Quotient[Tagged] {
    def eqv(that: Tagged): Boolean = value == that.value
    def eqvHash: Int = 0
    def next: Tagged = Tagged(value, tag + 1)
  }

  /** `q` and `q.next` are equal, so the measure does not decrease, whatever the sizes of their fields. */
  def loop(q: Tagged): Unit = {
    decreases(q)
    loop(q.next)
  }.ensuring(_ => false)
}
