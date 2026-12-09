import stainless.lang.{Option => _, Some => _, None => _, _}
import stainless.covcollection._

object TupleInCovOption {
  // The closest element, with its distance to `x`, the first one on ties
  def closest(ns: List[BigInt], x: BigInt, best: Option[(BigInt, BigInt)]): Option[(BigInt, BigInt)] = {
    ns match {
      case Nil => best
      case n :: rest =>
        val d = if (n <= x) x - n else n - x
        best match {
          case Some(p) if p._2 <= d => closest(rest, x, best)
          case _ => closest(rest, x, Some((n, d)))
        }
    }
  }.ensuring(res => (ns.nonEmpty || best.nonEmpty) == res.nonEmpty)

  def firstOnTies: Option[(BigInt, BigInt)] = {
    closest(List(3, 1), 2, None)
  }.ensuring(_ == Some((BigInt(3), BigInt(1))))
}
