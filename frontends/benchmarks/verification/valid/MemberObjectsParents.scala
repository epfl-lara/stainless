import stainless.lang._
import stainless.annotation._

// Objects defined in classes and traits that extend member classes, and objects of generic classes and of
// classes whose instances have an identity
object MemberObjectsParents {
  // Objects extending member classes, in a cake with self types
  trait Types { self: Trees =>
    sealed abstract class Type {
      def width: BigInt
    }
    case class BVType(size: BigInt) extends Type {
      def width: BigInt = size
    }
    object BoolType extends Type {
      def width: BigInt = 1
    }
    // Extractors of a class with arguments, as for `object Int8Type extends BVTypeExtractor(8)`
    class BVOfSize(val size: BigInt) {
      def apply(): Type = BVType(size)
      def unapply(t: Type): Option[BigInt] = t match {
        case BVType(s) if s == size => Some(s)
        case _ => None()
      }
    }
    object Int8Type extends BVOfSize(8)
  }

  trait Exprs { self: Trees =>
    abstract class Expr {
      def getType: Type
    }
    case class BoolLit(b: Boolean) extends Expr {
      def getType: Type = BoolType
    }
    case class Byte(v: BigInt) extends Expr {
      // An object of the enclosing class, from a member class
      def getType: Type = Int8Type()
    }
    object True extends Expr {
      def getType: Type = BoolType
    }
  }

  trait Trees extends Types with Exprs {
    final def isBool(e: Expr): Boolean = e.getType == BoolType
    final def isByte(e: Expr): Boolean = e.getType match {
      case Int8Type(s) => s == 8
      case _ => false
    }
  }

  case object trees extends Trees

  def types(t: Trees): Unit = {
    assert(t.isBool(t.True))
    assert(t.isBool(t.BoolLit(false)))
    assert(t.isByte(t.Byte(3)))
    assert(!t.isByte(t.True))
    assert(t.True.getType.width == 1)
    assert(t.Int8Type.size == 8)
  }

  // An object of a class whose instances have an identity: the objects of two instances are different
  class Box(val n: BigInt) {
    object Get {
      def value: BigInt = n
    }
  }

  def boxes: Unit = {
    val b1 = new Box(1)
    val b2 = new Box(1)
    assert(b1.Get == b1.Get)
    assert(b1.Get != b2.Get)
    assert(b1.Get.value == b2.Get.value)
  }

  // An object of a generic class
  class Cell[T](val v: T) {
    object Get {
      def apply(): T = v
      val twice: (T, T) = (v, v)
    }
  }

  def cells: Unit = {
    val c = new Cell[BigInt](3)
    assert(c.Get() == 3)
    assert(c.Get.twice._2 == 3)
  }
}
