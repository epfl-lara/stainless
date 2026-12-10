import stainless.annotation.*
import stainless.io.*

/** `@extern` functions that are implemented in C with `@cCode.function`: GenC uses their C code, and ignores their
 *  Scala bodies, which can thus use the features of Scala that Stainless does not support, or that it rejects.
 */
object ExternManualBody:

  /** The Scala body uses a Java collection, exceptions and strings, which Stainless does not support. */
  @extern
  @cCode.function(
    code = """
      |int32_t __FUNCTION__(int32_t x) {
      |  return x > 1000 ? 1000 : x;
      |}
      |""",
    headerIncludes = "",
    cIncludes = ""
  )
  def clamp(x: Int): Int = {
    require(0 <= x)
    val seen = new java.util.ArrayList[String]()
    try
      seen.add(x.toString)
      if seen.size() > 1 then throw new IllegalStateException("unreachable") else math.min(x, 1000)
    catch
      case _: NumberFormatException => 0
  }.ensuring(res => 0 <= res && res <= 1000)

  /** The Scala body would be rejected if it were not ignored: it tests functions for equality. The function is
   *  `@gencVisible`, but its C implementation prevails.
   */
  @extern @gencVisible
  @cCode.function(
    code = """
      |int32_t __FUNCTION__(int32_t x) {
      |  return x / 2;
      |}
      |""",
    headerIncludes = "",
    cIncludes = ""
  )
  def half(x: Int): Int = {
    require(0 <= x)
    val halve = (y: Int) => y / 2
    val shift = (y: Int) => y >> 1
    if halve == shift then shift(x) else halve(x)
  }.ensuring(res => 0 <= res && res <= x)

  def clampedHalf(x: Int): Int = {
    require(0 <= x)
    half(clamp(x))
  }.ensuring(res => 0 <= res && res <= 1000)

  @cCode.`export`
  def main(): Unit =
    @ghost implicit val state: State = newState
    StdOut.println(clampedHalf(42))   // 21
    StdOut.println(clampedHalf(5000)) // 500
