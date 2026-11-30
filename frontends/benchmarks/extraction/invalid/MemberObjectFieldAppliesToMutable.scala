import stainless.lang._
import stainless.annotation._

object MemberObjectFieldAppliesToMutable {
  // A function value may read the mutable state of its arguments, and `T` is @mutable
  class Box[@mutable T](val t: T, val measure: T => BigInt) {
    object O {
      val m: BigInt = measure(t)
    }
  }
}
