import stainless.annotation._

// Two exported functions have the same name, which both would keep in C.
object Helper {

  @cCode.`export`
  def step(x: Int): Int = x

}

object ExportedSameName {

  @cCode.`export`
  def step(x: Int): Int = x

}
