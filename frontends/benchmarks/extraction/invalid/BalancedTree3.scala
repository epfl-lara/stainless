import stainless.lang._

object BalancedTree3 {
  case class AVLTree(var root: AVL)

  sealed abstract class AVL {
    def height: BigInt
  }

  case class Empty() extends AVL {
    def height: BigInt = 0
  }

  case class Node(var height: BigInt, var key: BigInt, var left: AVL, var right: AVL) extends AVL

  def insert(tree: AVLTree, e: BigInt): Unit = {
    tree.root match {
      case Empty() => tree.root = Node(1, e, Empty(), Empty())
      case n: Node => insertNode(n, e)
    }
  }

  def insertNode(n: Node, e: BigInt): Unit = {
    if (e <= n.key) {
      n.left match {
        case Empty() => n.left = Node(1, e, Empty(), Empty())
        case l: Node => insertNode(l, e)
      }
    } else {
      n.right match {
        case Empty() => n.right = Node(1, e, Empty(), Empty())
        case r: Node => insertNode(r, e)
      }
    }

    updateHeight(n)
    rebalance(n)
  }

  def updateHeight(n: Node): Unit = {
    val l = n.left.height
    val r = n.right.height

    n.height = 1 + (if (l > r) l else r)
  }

  def rotateRight(n: Node): Unit = {
    require(n.left.isInstanceOf[Node])

    val l = n.left.asInstanceOf[Node]
    val k = n.key

    n.key = l.key
    l.key = k

    n.left = l.left
    l.left = l.right

    l.right = n.right
    n.right = l

    updateHeight(l)
    updateHeight(n)
  }

  def rotateLeft(n: Node): Unit = {
    require(n.right.isInstanceOf[Node])

    val r = n.right.asInstanceOf[Node]
    val k = n.key

    n.key = r.key
    r.key = k

    n.right = r.right
    r.right = r.left

    r.left = n.left
    n.left = r

    updateHeight(r)
    updateHeight(n)
  }

  def rebalance(n: Node): Unit = {
    val balance = n.left.height - n.right.height

    if (balance > 1 && n.left.isInstanceOf[Node]) {
      val l = n.left.asInstanceOf[Node]
      if (l.right.height > l.left.height && l.right.isInstanceOf[Node]) {
        rotateLeft(l)
      }

      rotateRight(n)
    } else if (balance < -1 && n.right.isInstanceOf[Node]) {
      val r = n.right.asInstanceOf[Node]
      if (r.left.height > r.right.height && r.left.isInstanceOf[Node]) {
        rotateRight(r)
      }

      rotateLeft(n)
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
    insert(tree, 5)

    assert(isLeaf(tree.root, 5))
  }

  def insertNoRotation(): Unit = {
    val tree = AVLTree(Empty())
    insert(tree, 2)
    insert(tree, 1)
    insert(tree, 3)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertLeftLeft(): Unit = {
    val tree = AVLTree(Empty())
    insert(tree, 3)
    insert(tree, 2)
    insert(tree, 1)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertRightRight(): Unit = {
    val tree = AVLTree(Empty())
    insert(tree, 1)
    insert(tree, 2)
    insert(tree, 3)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertLeftRight(): Unit = {
    val tree = AVLTree(Empty())
    insert(tree, 3)
    insert(tree, 1)
    insert(tree, 2)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }

  def insertRightLeft(): Unit = {
    val tree = AVLTree(Empty())
    insert(tree, 1)
    insert(tree, 3)
    insert(tree, 2)

    assert(isBalancedTriple(tree.root, 1, 2, 3))
  }
}
