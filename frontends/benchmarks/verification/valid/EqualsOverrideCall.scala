import stainless.lang.*
import stainless.annotation.*
import stainless.collection.*

object EqualsOverrideCall:
  // A class can override `equals`, and calling it directly uses its specification
  case class Q(x: BigInt, y: BigInt):
    override def equals(that: Any): Boolean = {
      that match
        case Q(x2, _) => x == x2
        case _ => false
    }.ensuring(res =>
      that match
        case q: Q => res == (x == q.x)
        case _ => !res
    )

  def sameX(q1: Q, q2: Q): Unit = {
    require(q1.x == q2.x)
    assert(q1.equals(q2))
  }

  def differentX(q1: Q, q2: Q): Unit = {
    require(q1.x != q2.x)
    assert(!q1.equals(q2))
  }

  // `LArray.equals` compares the elements
  @ghost
  def sameElements(a1: LArray[BigInt], a2: LArray[BigInt]): Unit = {
    require(a1.toList() == a2.toList())
    LArray.lemmaEquals(a1, a2)
    assert(a1.equals(a2))
  }
