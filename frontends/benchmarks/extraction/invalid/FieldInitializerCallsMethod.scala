import stainless.lang._

object FieldInitializerCallsMethod {
  // The method may read mutable fields
  class C(var x: BigInt) {
    def get: BigInt = x
    val snap: BigInt = get
  }
}
