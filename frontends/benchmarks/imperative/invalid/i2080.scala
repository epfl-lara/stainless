object i2080 {
  case class Box(var x: BigInt)

  def f(i: Int, j: Int, k: Int): Unit = {
    require(i == 0 && j == 0 && k == 1)

    val a = Array(Box(0), Box(0))
    val b = Box(1)
    a(i) = b
    a(k) = b
    a(j) = Box(2)

    a(k).x = 3
    assert(a(i).x == 3)
  }

  def main(args: Array[String]): Unit = f(0, 0, 1)
}
