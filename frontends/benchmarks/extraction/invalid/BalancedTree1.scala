import stainless.lang._

object BalancedTree1 {
  case class AVLTree(var root: AVL) {
    def insert(e: BigInt): Unit = {
      root match {
        case Empty() => root = Node(1, e, Empty(), Empty())
        case n: Node => n.insert(e)
      }
    }
  }

  sealed abstract class AVL {
    def height: BigInt
  }

  case class Empty() extends AVL {
    def height: BigInt = 0
  }

  case class Node(var height: BigInt, var key: BigInt, var left: AVL, var right: AVL) extends AVL {
    def insert(e: BigInt): Unit = {
      if (e <= key) {
        left match {
          case Empty() => left = Node(1, e, Empty(), Empty())
          case l: Node => l.insert(e)
        }
      } else {
        right match {
          case Empty() => right = Node(1, e, Empty(), Empty())
          case r: Node => r.insert(e)
        }
      }

      updateHeight()
      rebalance()
    }

    def updateHeight(): Unit = {
      val l = left.height
      val r = right.height

      height = 1 + (if (l > r) l else r)
    }

    def rotateRight(): Unit = {
      require(left.isInstanceOf[Node])

      val l = left.asInstanceOf[Node]
      val k = key

      key = l.key
      l.key = k

      left = l.left
      l.left = l.right

      l.right = right
      right = l

      l.updateHeight()
      updateHeight()
    }

    def rotateLeft(): Unit = {
      require(right.isInstanceOf[Node])

      val r = right.asInstanceOf[Node]
      val k = key

      key = r.key
      r.key = k
      right = r.right
      r.right = r.left
      r.left = left
      left = r

      r.updateHeight()
      updateHeight()
    }

    def rebalance(): Unit = {
      val balance = left.height - right.height

      if (balance > 1 && left.isInstanceOf[Node]) {
        val l = left.asInstanceOf[Node]
        if (l.right.height > l.left.height && l.right.isInstanceOf[Node]) {
          l.rotateLeft()
        }

        rotateRight()
      } else if (balance < -1 && right.isInstanceOf[Node]) {
        val r = right.asInstanceOf[Node]
        if (r.left.height > r.right.height && r.left.isInstanceOf[Node]) {
          r.rotateRight()
        }

        rotateLeft()
      }
    }
  }

  def isLeaf(t: AVL, key: BigInt): Boolean = t match {
    case Node(1, k, Empty(), Empty()) => k == key
    case _ => false
  }

  def isBalancedTriple(t: AVL, low: BigInt, mid: BigInt, high: BigInt): Boolean = t match {
    case Node(2, k, l, r) => k == mid && isLeaf(l, low) && isLeaf(r, high)
    case _ => false
  }

  def insertSingle(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(5)

    assert(isLeaf(tree.root, 5))
  }

  def insertNoRotation(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(2)
    tree.insert(1)
    tree.insert(3)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertLeftLeft(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(3)
    tree.insert(2)
    tree.insert(1)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertRightRight(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(1)
    tree.insert(2)
    tree.insert(3)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertLeftRight(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(3)
    tree.insert(1)
    tree.insert(2)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertRightLeft(): Unit = {
    val tree = AVLTree(Empty())
    tree.insert(1)
    tree.insert(3)
    tree.insert(2)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }
}
