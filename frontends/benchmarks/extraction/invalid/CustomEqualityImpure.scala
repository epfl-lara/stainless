object CustomEqualityImpure {
  class Counter(var comparisons: Int, val x: Int) extends stainless.lang.EqualsLaws[Counter] {
    override def equals(that: Any): Boolean = {
      comparisons += 1
      that match {
        case c: Counter => x == c.x
        case _ => false
      }
    }
  }

  def test(a: Counter, b: Counter): Boolean = a == b
}
