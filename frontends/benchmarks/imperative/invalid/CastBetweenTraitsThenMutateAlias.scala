object CastBetweenTraitsThenMutateAlias {
  sealed trait A
  sealed trait B
  case class AB(var x: BigInt) extends A with B

  def f(a: A): Unit = {
    require(a.isInstanceOf[AB] && a.asInstanceOf[AB].x == 0)

    val b = a.asInstanceOf[B]
    val c = b.asInstanceOf[AB]
    c.x = 1

    assert(a.asInstanceOf[AB].x == 0)
  }
}
