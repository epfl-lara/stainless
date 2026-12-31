import stainless.lang._

object QuotientMeasure {
  case class Tagged(value: BigInt, tag: BigInt) extends Quotient[Tagged] {
    require(value >= 0)
    def eqv(that: Tagged): Boolean = value == that.value
    def eqvHash: Int = 0
    def get: BigInt = value
    def pred: Tagged = {
      require(value > 0)
      Tagged(value - 1, tag)
    }
  }

  /** A member that respects the equivalence measures the values of the quotient. */
  def countdown(q: Tagged): BigInt = {
    require(q.get >= 0)
    decreases(q.get)
    if (q.get == 0) BigInt(0) else countdown(q.pred)
  }.ensuring(_ == 0)

  sealed abstract class Tags
  case class Empty() extends Tags
  case class Item(head: Tagged, tail: Tags) extends Tags

  /** The size of a type that holds values of the quotient still decreases with its other fields. */
  def sum(tags: Tags): BigInt = {
    decreases(tags)
    tags match {
      case Empty() => BigInt(0)
      case Item(head, tail) => head.get + sum(tail)
    }
  }

  def drop(tags: Tags): Tags = tags match {
    case Item(_, Item(_, tail)) => drop(tail)
    case other => other
  }
}
