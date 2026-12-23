import stainless.lang._

object QuotientConstructor {
  sealed abstract class Tree extends Quotient[Tree] {
    def eqv(that: Tree): Boolean = key == that.key
    def eqvHash: Int = 0

    /** Leaves are unordered pairs, but a node tells the order of the pair that it holds. */
    private def key: (BigInt, BigInt, BigInt) = this match {
      case Leaf(a, b) => if (a <= b) (BigInt(0), a, b) else (BigInt(0), b, a)
      case Node(Leaf(a, b)) => (BigInt(1), a, b)
      case Node(Node(_)) => (BigInt(2), BigInt(0), BigInt(0))
    }
  }
  case class Leaf(a: BigInt, b: BigInt) extends Tree
  /** Its constructor gives values that aren't equivalent on equivalent leaves. */
  case class Node(t: Tree) extends Tree

  def node(t: Tree): Tree = Node(t)

  def test(x: BigInt, y: BigInt): Unit = {
    require(x < y)
    assert(node(Leaf(x, y)) == node(Leaf(y, x))) // false at runtime
  }
}
