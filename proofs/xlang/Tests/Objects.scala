import stainless.lang.*

object Objects {
  sealed abstract class Base {
    def next(): BigInt
  }
  case class Box(value: BigInt) extends Base {
    def next(): BigInt = value + 1
  }
  case class Counter(var x: BigInt)

  def dispatch(b: Base): BigInt = b.next()
  def dispatched(): BigInt = dispatch(Box(8))

  def stateful(): BigInt = {
    val c = Counter(4)
    c.x = c.x + 1
    c.x
  }

  def local(n: BigInt): BigInt = {
    def add(k: BigInt): BigInt =
      if (k <= 0) n else 1 + add(k - 1)
    add(3)
  }

  def localClass(n: BigInt): BigInt = {
    case class Add(x: BigInt) {
      def result(): BigInt = x + n
    }
    Add(4).result()
  }
}
