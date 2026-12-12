import stainless.annotation._

// An exported function keeps its name in C, where `register` is a keyword.
object ExportedReservedName {

  @cCode.`export`
  def register(x: Int): Int = x

}
