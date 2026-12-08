import stainless.annotation._
import stainless.lang._

object FloatTypeParams {
  // A float can only be passed for a type parameter or member whose values are never compared (`@noeq`)
  case class Box[@noeq X](x: X)

  trait One {
    @noeq type T
    def f(t: T): Box[T]
  }

  case object OneImplFloat extends One {
    type T = Float
    def f(t: T): Box[T] = Box(t)
  }

  case object OneImplDouble extends One {
    type T = Double
    def f(t: T): Box[T] = Box(t)
  }

  @noeq abstract class Test[@noeq A] {
    def something: A
  }

  case class FooBar[@noeq B, @noeq C](b: B, c: C) extends Test[B] {
    def something: B = b
  }

  def test = {
    FooBar(3.14f, 2.72d).something == 3.14f && FooBar(2.72d, 3.14f).something == 2.72d
  }.holds
}
