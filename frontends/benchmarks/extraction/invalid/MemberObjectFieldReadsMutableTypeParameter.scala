import stainless.lang._
import stainless.annotation._

object MemberObjectFieldReadsMutableTypeParameter {
  // The equality of values of the @mutable type parameter `T` reads their contents
  class Box[@mutable T](val t: T, val u: T) {
    object O {
      val same: Boolean = t == u
    }
  }
}
