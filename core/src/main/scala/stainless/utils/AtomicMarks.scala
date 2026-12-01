/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import inox.collections.ConcurrentLookupMap

/** Set of marks that are atomically set. */
class AtomicMarks[A] {

  /**
   * Atomically set the mark for [[a]].
   *
   * Returns [[true]] if the mark was **not** set before,
   * [[false]] on subsequent call for the same [[a]] until
   * a call to [[clear]].
   */
  def compareAndSet(a: A): Boolean = underlying.putIfAbsent(a, unusedValue).isEmpty

  /**
   * Clear all marks.
   */
  def clear(): Unit = underlying.clear()

  private type UnusedType = Unit
  private val unusedValue = ()
  private val underlying = ConcurrentLookupMap.empty[A, UnusedType]

}

