import stainless.annotation.noeq
import stainless.lang.*
import stainless.lang.StaticChecks

/** What remains allowed in the bodies of classes and traits: definitions, imports, exports and `require`. */
object ClassBodyDefinitions:

  def pure(x: BigInt): BigInt = x + 1

  case class Inv(x: BigInt):
    require(x >= 0, "x must be non-negative")
    require(x < 100)

  case class StaticInv(x: BigInt):
    StaticChecks.require(x >= 0)

  class Base(x: BigInt):
    def get: BigInt = x

  class Defs(x: BigInt):
    import ClassBodyDefinitions.pure as p
    type Res = BigInt
    val y: Res = p(x)
    lazy val z: Res = p(y)
    def w: Res = z + y
    private val base = Base(x)
    export base.get

  @noeq trait T:
    require(true)
    def f: BigInt
    val g: BigInt = 0

  def anon(): T = new T:
    def f: BigInt = 1
