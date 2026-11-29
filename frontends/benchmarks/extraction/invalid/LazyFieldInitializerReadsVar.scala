import stainless.lang._

object LazyFieldInitializerReadsVar {
  // Scala evaluates `snap` once, at its first access
  class C(var x: BigInt) {
    lazy val snap: BigInt = x
  }
}
