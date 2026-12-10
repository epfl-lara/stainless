import stainless.annotation.*
import stainless.io.*

/** The bodies of the local `@extern @gencVisible` functions are compiled by GenC, and are not verified.
 *
 *  The assertions of these bodies do not hold: verification fails if it sees them.
 */
object LocalExternBody:

  def twice(x: Int): Int =
    require(0 <= x && x <= 1000)
    @extern @gencVisible
    def double(y: Int): Int = {
      require(0 <= y && y <= 1000)
      assert(y == 0) // Not verified
      y + y
    }.ensuring(res => 0 <= res && res <= 2000)
    double(x)
  .ensuring(res => 0 <= res && res <= 2000)

  /** Not compiled: only verification sees this function. */
  def viaLocalClass(x: Int): Int =
    case class Local(v: Int):
      @extern @gencVisible
      def get(y: Int): Int = {
        assert(y == 0) // Not verified
        v
      }
    Local(x).get(x)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(twice(21)) // 42
