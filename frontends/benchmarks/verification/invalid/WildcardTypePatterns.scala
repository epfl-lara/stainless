import stainless.lang._
import stainless.collection._

// A type pattern with wildcards holds of every instance of the class, as it does at runtime
object WildcardTypePatterns {
  case class Elems[T](xs: List[T])

  def isElems(x: Any): Boolean = x match {
    case _: Elems[?] => true
    case _ => false
  }

  def notBooleans(b: Elems[Boolean]): Unit = {
    assert(!isElems(b))
  }
}
