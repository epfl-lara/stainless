import stainless.lang._

object QuotientOpenHierarchy {
  trait Named

  sealed abstract class Num extends Quotient[Num] {
    def value: BigInt
    def eqv(that: Num): Boolean = value == that.value
    def eqvHash: Int = 0
  }

  /** The hierarchy of `Num` does not become a sort, as this class also extends `Named`. */
  case class Lit(value: BigInt, tag: BigInt) extends Num with Named
}
