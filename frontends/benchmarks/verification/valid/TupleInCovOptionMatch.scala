import stainless.lang.{Option => _, Some => _, None => _, _}
import stainless.covcollection._

object TupleInCovOptionMatch {
  // A single sub-pattern binds the whole tuple
  def second(o: Option[(BigInt, BigInt)]): BigInt = {
    o match {
      case Some(p) => p._2
      case _ => BigInt(0)
    }
  }.ensuring(res => o.isEmpty || res == o.get._2)
}
