import stainless.annotation.*
import stainless.io.*

object IgnoredValAccess:
  final case class Box(x: Int):
    require(0 <= x && x <= 1000)
    @ignore @gencVisible val twice: Int = x + x

    // Verification does not see `twice`: only the @ignore @gencVisible functions and the bodies of the
    // @extern @gencVisible ones can use it
    def double: Int = twice

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(Box(21).double)
