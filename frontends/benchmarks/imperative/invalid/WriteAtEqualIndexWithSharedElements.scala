object WriteAtEqualIndexWithSharedElements {
  case class Box(var value: BigInt)

  def f(i: Int, j: Int, k: Int): Unit = {
    require(i == 0 && j == 0 && k == 1)

    val a = Array(Box(0), Box(0))
    val shared = Box(1)
    a(i) = shared
    a(k) = shared
    a(j) = Box(2)

    a(k).value = 3
    assert(a(i).value == 3)
  }
}
