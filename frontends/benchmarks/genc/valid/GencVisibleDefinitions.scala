import stainless.lang.{ghost => ghostExpr, *}
import stainless.annotation.*
import stainless.io.*
import stainless.lang.StaticChecks.*

/** A counter whose specification is a mathematical integer, and which GenC compiles with a machine integer.
 *
 *  Verification does not see the definitions annotated with `@ignore @gencVisible` (the field `ticks` and the
 *  function `increment`), and only uses the contracts of the methods annotated with `@extern @gencVisible`. GenC
 *  compiles all of them, and drops the ghost field `count`.
 */
object GencVisibleDefinitions:

  final case class Counter(@ignore @gencVisible private var ticks: Int, @ghost private var count: BigInt):
    require(0 <= count && count <= 1000)

    @ghost
    def value: BigInt = count

    @extern @gencVisible @pure
    def read: Int = {
      ticks
    }.ensuring(res => BigInt(res) == value)

    @extern @gencVisible
    def tick(): Unit = {
      require(value < 1000)
      ticks = increment(ticks)
      ghostExpr { count = count + 1 }
    }.ensuring(_ => value == old(this).value + 1)

  /** Only used in the bodies that GenC compiles. */
  @ignore @gencVisible
  def increment(x: Int): Int = x + 1

  def tickTwice(c: Counter): Unit =
    require(c.value <= 998)
    c.tick()
    c.tick()
  .ensuring(_ => c.value == old(c).value + 2)

  def printCounter()(implicit @ghost state: State): Unit =
    val c = Counter(0, BigInt(0))
    tickTwice(c)
    StdOut.println(c.read) // 2
    c.tick()
    StdOut.println(c.read) // 3

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    printCounter()
