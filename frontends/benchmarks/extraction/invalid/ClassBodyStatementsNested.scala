import stainless.lang.*

/** Statements in the bodies of member classes, local classes and objects, which are not extracted and must be rejected. */
object ClassBodyStatementsNested:

  def pure(x: BigInt): BigInt = x + 1

  class Outer(x: BigInt):
    pure(x) // not allowed here

    class Member(y: BigInt):
      require(y >= 0) // allowed: a class invariant
      pure(y) // not allowed here

    object MemberObject:
      pure(0) // not allowed here
      require(true) // not allowed inside objects

  object Inner:
    pure(0) // not allowed here

  def local(x: BigInt): BigInt =
    case class Local(y: BigInt):
      require(y >= 0) // allowed: a class invariant
      pure(y) // not allowed here
      def get: BigInt = y
    Local(x).get
