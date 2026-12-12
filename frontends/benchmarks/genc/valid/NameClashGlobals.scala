import stainless.annotation._
import stainless.io._
import stainless.lang._

// Constants, functions and global variables of different objects have the same names, which are also the names
// of local variables. GenC names each of these definitions after its object too, so that the local variables
// keep their names. A local variable that has the name of a single function gets a number instead.
object A {
  val limit: Int = 10
}

object Rect {
  def area(w: Int): Int = w
}

object NameClashGlobals {
  @cCode.global
  case class Hits(var count: Int = 0)

  @cCode.global
  case class Misses(var count: Int = 0)

  def miss(n: Int)(implicit m: Misses): Unit = {
    require(0 <= n && n <= 10 && 0 <= m.count && m.count <= 100)
    val count: Int = n + 1
    m.count = m.count + count
  }

  // The local variable `helper` has the name of the local function, and is in its scope in C
  def run(n: Int): Int = {
    require(0 <= n && n <= 100)
    val r: Int = {
      val helper: Int = n + 1
      helper + helper
    }
    def helper(i: Int): Int = {
      require(0 <= i && i <= 100)
      i + r
    }
    helper(3)
  }

  // Two local functions of different functions have the same name
  def up(n: Int): Int = {
    require(0 <= n && n <= 100)
    def move(i: Int): Int = {
      require(0 <= i && i <= 100)
      i + n
    }
    move(1)
  }

  def down(n: Int): Int = {
    require(0 <= n && n <= 100)
    def move(i: Int): Int = {
      require(0 <= i && i <= 100)
      n - i
    }
    move(1)
  }

  @cCode.`export`
  def main(): Unit = {
    implicit val state: State = newState
    implicit val h: Hits = Hits()
    implicit val m: Misses = Misses()
    val limit: Int = A.limit + B.limit
    StdOut.println(limit) // Expected: 30
    val area: Int = Rect.area(2) + Square.area(3)
    StdOut.println(area) // Expected: 5
    h.count = 1
    miss(2)
    StdOut.println(h.count) // Expected: 1
    StdOut.println(m.count) // Expected: 3
    StdOut.println(run(1)) // Expected: 7
    StdOut.println(up(5)) // Expected: 6
    StdOut.println(down(5)) // Expected: 4
  }
}

// These definitions come after their uses: the names do not depend on the order of the definitions
object B {
  val limit: Int = 20
}

object Square {
  def area(s: Int): Int = s
}
