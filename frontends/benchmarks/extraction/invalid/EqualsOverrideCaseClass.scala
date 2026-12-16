import stainless.lang.*
import stainless.annotation.*

// Only a class that is not a case class can override `equals`: Stainless compares the values of case classes
// structurally, in `==`, in patterns and in the solver
object EqualsOverrideCaseClass:
  case class Q(x: BigInt, y: BigInt):
    override def equals(that: Any): Boolean = that match
      case q: Q => x == q.x
      case _ => false

  case object O:
    override def equals(that: Any): Boolean = true

  // Also when `equals` is `@extern`
  case class E(x: BigInt):
    @extern
    override def equals(that: Any): Boolean = true

  // A case class inherits the `equals` of its parents: Scala does not generate one for it then
  sealed trait Base:
    override def equals(that: Any): Boolean = that.isInstanceOf[Base]

  case class Derived(n: BigInt) extends Base

  // An `equals` that does not take `Any` is an overload, which `==` does not call: it is accepted
  case class R(x: BigInt):
    def equals(that: R): Boolean = x == that.x
