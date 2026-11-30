import stainless.lang._

object ImmutableFieldCaptureMutation {
  case class Point(x: BigInt, y: BigInt)

  case class A(val v: BigInt, val p: Point, var m: BigInt) {
    def f(): BigInt => BigInt = x => v + x
    // A chain of reads: `p` is of immutable type
    def g(): BigInt => BigInt = x => p.x + p.y + x
  }

  // The lambdas keep reading `v` and `p` after `m` is mutated
  def mutateAfterCreation(a: A): Unit = {
    val f = a.f()
    val g = a.g()
    a.m = a.m + 1
    assert(f(1) == a.v + 1)
    assert(g(0) == a.p.x + a.p.y)
  }

  // A local lambda capturing a parameter of mutable type, and an alias of it
  def localLambda(a: A): Unit = {
    val b = a
    val h = (x: BigInt) => a.v + b.p.x + x
    a.m = 42
    b.m = 43
    assert(h(0) == a.v + a.p.x)
    assert(a.m == 43)
  }

  // The values are read when the lambda is created
  def readAtCreation(a: A): Unit = {
    val f = (x: BigInt) => a.v
    assert(f(0) == a.v)
  }
}
