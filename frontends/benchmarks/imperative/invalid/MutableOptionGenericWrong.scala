import stainless.lang._
import stainless.annotation._

object MutableOptionGenericWrong {
  sealed abstract class MutableOption[@mutable T] {
    def isDefined: Boolean = this.isInstanceOf[MutableSome[T]]

    def get: T = {
      require(isDefined)

      this.asInstanceOf[MutableSome[T]].value
    }
  }

  case class MutableSome[@mutable T](var value: T) extends MutableOption[T]
  case class MutableNone[@mutable T]() extends MutableOption[T]

  case class Box(var value: BigInt)

  def replace[@mutable T](o: MutableSome[T], x: T): Unit = {
    o.value = x
  }

  def getOrElse[@mutable T](o: MutableOption[T], default: T): T = {
    o match {
      case MutableSome(x) => x
      case MutableNone() => default
    }
  }

  def mutateThroughGet(): Unit = {
    val b = Box(1)
    val o: MutableOption[Box] = MutableSome(b)

    o.get.value = 2

    assert(b.value == 1)
  }

  def replaceThenMutate(): Unit = {
    val b = Box(1)
    val c = Box(5)
    val o = MutableSome(b)

    replace(o, c)
    c.value = 6

    assert(o.get.value == 5)
    assert(b.value == 1)
  }

  def swapThenMutate(): Unit = {
    def swap(a: MutableSome[Box], b: MutableSome[Box]): Unit = {
      val t = a.value
      a.value = b.value
      b.value = t
    }

    val b = Box(1)
    val c = Box(2)
    val o1 = MutableSome(b)
    val o2 = MutableSome(c)

    swap(o1, o2)
    b.value = 10

    assert(o1.get.value == 2)
    assert(o2.get.value == 1)
  }

  def getOrElseThenMutate(): Unit = {
    val b = Box(1)
    val d = Box(0)
    val o: MutableOption[Box] = MutableSome(b)

    val x = getOrElse(o, d)
    x.value = 7

    assert(b.value == 1)
    assert(d.value == 0)
  }
}
