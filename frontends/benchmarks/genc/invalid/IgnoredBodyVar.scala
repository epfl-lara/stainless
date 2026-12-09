import stainless.annotation.*
import stainless.io.*

object IgnoredBodyVar:

  final case class Counter(start: Int):

    // GenC compiles the @ignore definitions, but a mutable field has to be a constructor parameter:
    // GenC rejects this one, instead of dropping it as verification does
    @ignore var ticks: Int = 0

    @extern
    def tick(): Unit =
      ticks = ticks + 1

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    val c = Counter(0)
    c.tick()
    StdOut.println(c.start)
