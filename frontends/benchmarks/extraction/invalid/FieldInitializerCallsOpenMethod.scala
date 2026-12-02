import stainless.lang._

object FieldInitializerCallsOpenMethod {
  // `Shape` may have unknown subclasses, whose `size` could read mutable state
  trait Shape {
    def size: BigInt
  }

  class C(var x: BigInt, val s: Shape) {
    object O {
      val n: BigInt = s.size
    }
  }
}
