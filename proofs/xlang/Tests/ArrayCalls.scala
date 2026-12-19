object ArrayCalls {
  def sortedHead(): Int = {
    val a = Array(4, -2, 1, 1, 5)
    ArrayAlgorithms.insertionSort(a)
    a(0)
  }

  def reversedHead(): Int = {
    val a = Array(4, -2, 1, 1, 5)
    ArrayAlgorithms.reverse(a)
    a(0)
  }
}
