import stainless._
import stainless.lang._

object CallReplaceAtUnrelatedKnownIndex {
  case class Box(var value: Int)

  def mutateArrReplace(arr: Array[Box], i: Int, v: Int): Unit = {
    require(0 <= i && i < arr.length)
    arr(i) = Box(v)
  }

  def h2Replace(arr1: Array[Box], arr2: Array[Box], cond: Boolean, i: Int, j: Int): Unit = {
    require(0 <= i && i < arr1.length && i < arr2.length)
    require(0 <= j && j < arr1.length && j < arr2.length)

    val old1i = arr1(i).value
    val old1j = arr1(j).value
    val old2i = arr2(i).value
    val old2j = arr2(j).value

    val arr = if (cond) arr1 else arr2

    mutateArrReplace(arr, i, 456)

    assert((i != j) ==> (arr1(j).value == old1j && arr2(j).value == old2j))
    assert(cond ==> (arr2(i).value == old2i && arr2(j).value == old2j))
    assert(cond ==> (arr1(i).value == 456))
    assert(!cond ==> (arr1(i).value == old1i && arr1(j).value == old1j))
    assert(!cond ==> (arr2(i).value == 456))
  }
}
