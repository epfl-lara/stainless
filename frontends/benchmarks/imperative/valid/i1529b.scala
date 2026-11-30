import stainless.lang.*
import stainless.collection.*

object i1529b {
  case class Key(i: BigInt)
  case class Value(i: BigInt)
  type MutableMapAlias = MutableListMap[Key, Value]

  case class MutableMapWrapper(mm: MutableMapAlias)

  def test(mmw: MutableMapWrapper): Unit = {
    require(mmw.mm.contains(Key(42)) && mmw.mm(Key(42)) == Value(24))
    mmw.mm(Key(2)) = Value(4)
    val mmw2 = MutableMapWrapper(MutableListMap.empty)
    assert(!mmw2.mm.contains(Key(1)))
  }
}
