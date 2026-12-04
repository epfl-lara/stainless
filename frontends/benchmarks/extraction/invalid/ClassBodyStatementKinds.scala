import stainless.lang.*
import stainless.lang.StaticChecks

/** Statements other than `assert` in the bodies of classes and traits, which are not extracted and must be rejected. */
object ClassBodyStatementKinds:

  def pure(x: BigInt): BigInt = x + 1

  case class Cell(var value: BigInt)

  case class Literals(x: BigInt):
    42 // not allowed here
    "abc" // not allowed here
    () // not allowed here

  case class Calls(x: BigInt):
    pure(x) // not allowed here
    this.get // not allowed here
    Literals(x) // not allowed here
    ((y: BigInt) => y + 1)(x) // not allowed here
    def get: BigInt = x

  case class Specs(x: BigInt):
    assume(x > 0) // not allowed here
    StaticChecks.assert(x > 0) // not allowed here
    ghost(x) // not allowed here
    decreases(x) // not allowed here

  case class Control(x: BigInt):
    if (x > 0) pure(x) else pure(-x) // not allowed here
    x match // not allowed here
      case y if y > 0 => ()
      case _ => ()
    { val z = x; pure(z) } // not allowed here
    while (false) () // not allowed here

  case class Mutation(c: Cell):
    c.value = 0 // not allowed here

  trait T:
    pure(0) // not allowed here
