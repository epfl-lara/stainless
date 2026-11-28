import stainless.covcollection._

/** A class that holds a covariant list, and that a covariant list holds. */
object CovListOfHolder {
  case class Entry(key: BigInt, tags: List[BigInt])

  def firstTag(e: Entry): BigInt = if (e.tags.isEmpty) BigInt(0) else e.tags.head

  def keys(es: List[Entry]): List[BigInt] = {
    es.map(_.key)
  }.ensuring(_.size == es.size)
}
