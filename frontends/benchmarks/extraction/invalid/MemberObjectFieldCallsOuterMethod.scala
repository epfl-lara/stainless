import stainless.lang._

object MemberObjectFieldCallsOuterMethod {
  // `current` reads the mutable field `x` of the outer instance
  class C(var x: BigInt) {
    def current: BigInt = x
    object O {
      val snap: BigInt = current
    }
  }
}
