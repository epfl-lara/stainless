import stainless.lang._
import stainless.collection.List

object CastSharedLocation {
  sealed abstract class NodeOption {
    def isDefined: Boolean = this.isInstanceOf[SomeNode]

    def get: Node = {
      require(isDefined)

      this.asInstanceOf[SomeNode].node
    }
  }

  case class SomeNode(var node: Node) extends NodeOption
  case class NoNode() extends NodeOption

  case class Node(var value: BigInt, var next: NodeOption)

  case class LinkedList(var head: NodeOption) {
    def push_back(x: BigInt): Unit = {
      def iter(n: Node): Unit = {
        n.next match {
          case NoNode() => { n.next = SomeNode(Node(x, NoNode())) }
          case SomeNode(rest) => iter(rest)
        }
      }

      head match {
        case NoNode() => { head = SomeNode(Node(x, NoNode())) }
        case SomeNode(n) => iter(n)
      }
    }
  }

  def mutateThroughHead(): Unit = {
    val l = LinkedList(NoNode())
    l.push_back(0)
    l.push_back(1)

    val first = l.head.get
    first.value = 10

    assert(l.head.get.value == 10)
  }
}
