import stainless.lang._

object BalancedTree2 {
  sealed abstract class AVL {
    def height: BigInt
  }

  case class Branch(var height: BigInt, var key: BigInt, var left: AVL, var right: AVL) extends AVL {
    def updateHeight(): Unit = {
      val l = left.height
      val r = right.height

      height = 1 + (if (l > r) l else r)
    }

    def rotateRight(): Unit = {
      require(left.isInstanceOf[Branch])

      val l = left.asInstanceOf[Branch]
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
      require(right.isInstanceOf[Branch])

      val r = right.asInstanceOf[Branch]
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
      require(left.isInstanceOf[Branch] && left.asInstanceOf[Branch].right.isInstanceOf[Branch])

      val k = left.asInstanceOf[Branch].right.asInstanceOf[Branch].key

      left.asInstanceOf[Branch].rotateLeft()
      rotateRight()

      assert(key == k + 1)
    }
  }

  case class Empty() extends AVL {
    def height: BigInt = 0
  }
}
