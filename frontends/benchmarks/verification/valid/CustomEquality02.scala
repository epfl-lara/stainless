import stainless.lang._
import stainless.annotation._
import stainless.collection.Nil
import stainless.collection.Cons
import stainless.collection.List
import scala.reflect.ClassTag

object CustomEquality02 {

  class ListSet[A](val list: List[A]) extends EqualsLaws[ListSet[A]] {
    def toList(): List[A] = list
    override def equals(that: Any): Boolean = that match {
      case s: ListSet[A] @unchecked => this.list.content == s.list.content
      case _ => false
    }

    // The proofs of the methods of `EqualsLaws`: the type test `ListSet[A]` checks the type of every element of the list
    @ghost
    override def lawEqualsReflexive(a: ListSet[A]): {u: Unit with a == a} = {
      lemmaIsListOf(a.list)
    }

    @ghost
    override def lawEqualsSymmetric(a1: ListSet[A], a2: ListSet[A]): {u: Unit with (a1 == a2) ==> (a2 == a1)} = {
      lemmaIsListOf(a1.list)
    }
  }

  def isListOf[A](x: Any): Boolean = x match {
    case _: List[A] @unchecked => true
    case _ => false
  }

  @ghost @opaque
  def lemmaIsListOf[A](l: List[A]): Unit = {
    decreases(l)
    l match {
      case Cons(_, t) => lemmaIsListOf(t)
      case Nil() => ()
    }
  }.ensuring(_ => isListOf[A](l))

  def test(l1: List[Int], l2: List[Int], l3: List[Int]): Unit = {
    require(l1.length == 2 && l1.length == l2.length && l1.length == l3.length)
    require(l1(0) == l2(1) && l1(1) == l2(0))
    require(!l1.contains(l3(0)))
    val set1 = new ListSet(l1)
    val set2 = new ListSet(l2)
    val set3 = new ListSet(l3)

    assert(set1 == set2)
    assert(set1 != set3)
  }
}
