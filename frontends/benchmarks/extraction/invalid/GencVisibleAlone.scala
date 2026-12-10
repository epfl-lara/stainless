import stainless.annotation.*

object GencVisibleAlone:
  // @gencVisible keeps an @ignore or @extern definition for GenC: alone, it means nothing
  @gencVisible
  def twice(x: Int): Int =
    require(0 <= x && x <= 1000)
    2 * x
