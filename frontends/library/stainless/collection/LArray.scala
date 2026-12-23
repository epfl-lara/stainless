/* Copyright 2009-2025 EPFL, Lausanne */

package stainless.collection


import scala.reflect.ClassTag
import stainless.lang.{ghost => ghostExpr, *}
import stainless.annotation.*
import stainless.collection.{List, Cons, Nil}
import stainless.lang.StaticChecks.*

@library
object LArray {
  @opaque @pure def apply[T: ClassTag](size: BigInt, default: T): LArray[T] = {
    require(0 <= size && size <= BigInt(Int.MaxValue))
    new LArray[T](Array.fill[T](size.toInt)(default), List.fill(size)(default))
  }.ensuring(res =>
    res.size == size && res.toList() == List.fill(size)(default)
  )

  /** Creates the array along with its list, which is all that verification sees (the array is `@ignore @gencVisible`).
    *
    * GenC inlines it (it is `@cCode.inline`), so that the array is created in the caller: GenC does not support
    * returning an array, but supports allocating it in the function that uses it. For verification, it is a function
    * as any other.
    */
  @cCode.inline
  def apply[T: ClassTag](size: Int, default: T): LArray[T] = {
    require(0 <= size)
    new LArray[T](Array.fill[T](size)(default), List.fill(BigInt(size))(default))
  }.ensuring(res =>
    res.isize == size && res.size == BigInt(size) && res.toList() == List.fill(BigInt(size))(default)
  )

  /** `a.equals(b)` holds if and only if `a` and `b` have the same elements.
    *
    * The postcondition of `equals` gives it only when `b` passes its type test `LArray[T]`, which checks the type of
    * every element of `b.toList()`; `LArrayUtils.lemmaIsListOf` proves it by induction.
    */
  @ghost @opaque
  def lemmaEquals[T](a: LArray[T], b: LArray[T]): Unit = {
    LArrayUtils.lemmaIsListOf(b.toList())
    assert(LArrayUtils.isLArray[T](b))
  }.ensuring(_ => a.equals(b) == (a.toList() == b.toList()))
}

/** A mutable array, backed by a native `Array` at runtime, whose specification
  * is a `List`.
  *
  * Verification does not see the array (it is `@ignore @gencVisible`), as in `IArray`, so that `equals(other: Any)` can be
  * visible: with a visible `Array` field, its type test makes Stainless reject the program with "ADT Object must
  * appear only in strictly positive positions of Object". GenC however sees it, and compiles
  * `LArray` into a structure holding the array, without the ghost list.
  *
  * The specification is therefore the ghost field `_toList`, returned by `toList()`, rather than a `toList()` computed
  * from the array. Without a field visible to Stainless, all `LArray`s would be equal for Stainless, and the
  * postcondition of `update` would make it unsound.
  *
  * The methods that use the array are trusted (`@extern`): their postconditions, which relate the array to the list,
  * are axioms. The lemmas of `LArrayUtils` prove the list part of these axioms on arrays. GenC compiles the bodies of
  * those on `Int` indices, which are `@gencVisible`. The constructor is private, so that the array and the list are
  * only created together, by the companion object.
  */
@mutable
@library
class LArray[T] private (@ignore @gencVisible private var data: Array[T], @ghost private var _toList: List[T]) extends EqualsLaws[LArray[T]] {
  require(_toList.size <= BigInt(Int.MaxValue))

  /** The abstraction of this array: its elements, in order. */
  @ghost @pure
  def toList(): List[T] = _toList

  @extern @pure
  override def equals(other: Any): Boolean = {
    other match {
      case that: LArray[T] @unchecked =>
        if this.data.length != that.data.length then false
        else {
          var i = 0
          while (i < data.length) {
            if (data(i) != that.data(i)) return false
            i += 1
          }
          true
        }
      case _ => false
    }
  }.ensuring(res =>
    other match {
      case that: LArray[T] @unchecked => res == (this.toList() == that.toList())
      case _ => res == false
    }
  )

  /** The proof of the reflexivity of `equals` (see `EqualsLaws`): an `LArray[T]` passes the type test `LArray[T]`
    * of the postcondition of `equals`.
    */
  @ghost
  override def lawEqualsReflexive(a: LArray[T]): {u: Unit with a == a} = {
    LArrayUtils.lemmaIsListOf(a.toList())
  }

  @extern @pure
  def size: BigInt = {
    BigInt(data.length)
  }.ensuring(res => res == toList().size && 0 <= res && res <= BigInt(Int.MaxValue))

  @extern @gencVisible @pure
  def isize: Int = {
    data.length
  }.ensuring(res => res == size.toInt && BigInt(res) == size && BigInt(res) == toList().size && 0 <= res)

  @extern @pure
  def apply(i: BigInt): T = {
    require(0 <= i && i < size)
    data(i.toInt)
  }.ensuring(res => res == toList()(i))

  @extern @gencVisible @pure
  def apply(i: Int): T = {
    require(0 <= i && i < isize)
    data(i)
  }.ensuring(res => {
    LArrayUtils.compareIntPreservedByToBigInt(i, isize)
    res == toList()(BigInt(i))
  })

  @extern
  def update(i: BigInt, v: T): Unit = {
    require(0 <= i && i < size)
    data(i.toInt) = v
    _toList = _toList.updated(i, v)
  }.ensuring(_ => toList() == old(this).toList().updated(i, v))

  @extern @gencVisible
  def update(i: Int, v: T): Unit = {
    require(0 <= i && i < isize)
    data(i) = v
    ghostExpr { _toList = _toList.updated(BigInt(i), v) }
  }.ensuring(_ => {
    LArrayUtils.compareIntPreservedByToBigInt(i, old(this).isize)
    assert(BigInt(old(this).isize) == old(this).toList().size)
    assert(BigInt(i) < old(this).toList().size)
    toList() == old(this).toList().updated(BigInt(i), v)
  })
}

@library
object LArrayUtils {

  def isLArray[T](x: Any): Boolean = x match {
    case _: LArray[T] @unchecked => true
    case _            => false
  }

  def isListOf[T](x: Any): Boolean = x match {
    case _: List[T] @unchecked => true
    case _ => false
  }

  /** A `List[T]` passes the type test `List[T]`, which checks the type of its elements one by one. */
  @ghost @opaque
  def lemmaIsListOf[T](l: List[T]): Unit = {
    decreases(l)
    l match {
      case Cons(_, t) => lemmaIsListOf(t)
      case Nil() => ()
    }
  }.ensuring(_ => isListOf[T](l))

  /** The elements of `arr` from index `from` (included) to its end, in order.
    *
    * It is opaque, so that the VCs of the clients of `LArray` do not unroll it; the lemmas below unfold it.
    */
  @ghost @pure @opaque
  def arrayToList[T](arr: Array[T], from: Int): List[T] = {
    require(0 <= from && from <= arr.length)
    decreases(arr.length - from)
    if (from == arr.length) Nil[T]()
    else {
      additionIntPreservedByToBigInt(from, 1)
      Cons(arr(from), arrayToList(arr, from + 1))
    }
  }.ensuring(res => res.size == BigInt(arr.length) - BigInt(from))

  @ghost @opaque @inlineOnce
  def lemmaArrayToListApply[T](arr: Array[T], from: Int, i: Int): Unit = {
    require(0 <= from && from <= i && i < arr.length)
    decreases(i - from)
    unfold(arrayToList(arr, from))
    compareIntPreservedByToBigInt(from, i)
    compareIntPreservedByToBigInt(i, arr.length)
    additionIntPreservedByToBigInt(from, 1)
    if (from < i) lemmaArrayToListApply(arr, from + 1, i)
  }.ensuring(_ => arrayToList(arr, from)(BigInt(i) - BigInt(from)) == arr(i))

  /** Updating the array before `from` does not change its elements from `from` on. */
  @ghost @opaque @inlineOnce
  def lemmaArrayToListUpdatedBefore[T](arr: Array[T], from: Int, i: Int, v: T): Unit = {
    require(0 <= i && i < from && from <= arr.length)
    decreases(arr.length - from)
    unfold(arrayToList(arr, from))
    unfold(arrayToList(arr.updated(i, v), from))
    if (from < arr.length) {
      additionIntPreservedByToBigInt(from, 1)
      lemmaArrayToListUpdatedBefore(arr, from + 1, i, v)
    }
  }.ensuring(_ => arrayToList(arr.updated(i, v), from) == arrayToList(arr, from))

  @ghost @opaque @inlineOnce
  def lemmaArrayToListUpdated[T](arr: Array[T], from: Int, i: Int, v: T): Unit = {
    require(0 <= from && from <= i && i < arr.length)
    decreases(i - from)
    unfold(arrayToList(arr, from))
    unfold(arrayToList(arr.updated(i, v), from))
    compareIntPreservedByToBigInt(from, i)
    compareIntPreservedByToBigInt(i, arr.length)
    additionIntPreservedByToBigInt(from, 1)
    if (from < i) lemmaArrayToListUpdated(arr, from + 1, i, v)
    else lemmaArrayToListUpdatedBefore(arr, from + 1, i, v)
  }.ensuring(_ => arrayToList(arr.updated(i, v), from) == arrayToList(arr, from).updated(BigInt(i) - BigInt(from), v))

  @ghost @opaque
  def lemmaArrayToListFill[T: ClassTag](n: Int, d: T, from: Int): Unit = {
    require(0 <= from && from <= n)
    decreases(n - from)
    unfold(arrayToList(Array.fill[T](n)(d), from))
    compareIntPreservedByToBigInt(from, n)
    if (from < n) {
      additionIntPreservedByToBigInt(from, 1)
      lemmaArrayToListFill(n, d, from + 1)
      assert(Array.fill[T](n)(d)(from) == d)
      assert(BigInt(n) - BigInt(from) - 1 == BigInt(n) - BigInt(from + 1))
      unfold(List.fill(BigInt(n) - BigInt(from))(d))
      assert(arrayToList(Array.fill[T](n)(d), from) == Cons(d, arrayToList(Array.fill[T](n)(d), from + 1)))
      assert(List.fill(BigInt(n) - BigInt(from))(d) == Cons(d, List.fill(BigInt(n) - BigInt(from + 1))(d)))
      assert(arrayToList(Array.fill[T](n)(d), from + 1) == List.fill(BigInt(n) - BigInt(from + 1))(d))
      assert(arrayToList(Array.fill[T](n)(d), from) == List.fill(BigInt(n) - BigInt(from))(d))
    } else {
      assert(BigInt(n) - BigInt(from) == BigInt(0))
      unfold(List.fill(BigInt(n) - BigInt(from))(d))
    }
  }.ensuring(_ => arrayToList(Array.fill[T](n)(d), from) == List.fill(BigInt(n) - BigInt(from))(d))

  @opaque @inlineOnce @ghost
  def compareIntPreservedByToBigInt(a: Int, b: Int): Unit = {
  }.ensuring(_ => (a < b) == (BigInt(a) < BigInt(b)) && (a > b) == (BigInt(a) > BigInt(b)) && (a == b) == (BigInt(a) == BigInt(b)))

  @opaque @inlineOnce @ghost
  def additionIntPreservedByToBigInt(a: Int, b: Int): Unit = {
    require(BigInt(a) + BigInt(b) <= BigInt(Int.MaxValue) && BigInt(a) + BigInt(b) >= BigInt(Int.MinValue))
  }.ensuring(_ => BigInt(a + b) == BigInt(a) + BigInt(b))

  @opaque @inlineOnce @ghost
  def lemmaToIntBigIntConversionBothDirections(a: BigInt, b: Int): Unit = {
    require(Int.MinValue <= a && a <= Int.MaxValue)
  }.ensuring(_ => (a.toInt == b) == (a == BigInt(b)) && (a < BigInt(b)) == (a.toInt < b) && (a > BigInt(b)) == (a.toInt > b) && (a <= BigInt(b)) == (a.toInt <= b) && (a >= BigInt(b)) == (a.toInt >= b))

  @opaque @inlineOnce @ghost
  def lemmaConversionBackForth(a: BigInt): Unit = {
    require(Int.MinValue <= a && a <= Int.MaxValue)
  }.ensuring(_ => a == BigInt(a.toInt))
}
