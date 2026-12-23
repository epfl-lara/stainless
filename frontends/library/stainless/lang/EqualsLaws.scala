/* Copyright 2009-2025 EPFL, Lausanne */

package stainless.lang

import stainless.annotation._

/** States that the `equals` of `A` is an equivalence relation.
  *
  * A class `C` that overrides `equals` extends `EqualsLaws[C]`. Stainless then checks the three methods for the
  * `equals` of `C`. When it cannot prove one alone, the class gives the proof by overriding it:
  *
  * {{{
  * @ghost
  * override def lawEqualsSymmetric(a1: C, a2: C): {u: Unit with (a1 == a2) ==> (a2 == a1)} = proof(a1, a2)
  * }}}
  *
  * The trait is a ghost trait (`@ghost`): Stainless verifies the class as if it did not extend it.
  */
@library @ghost
trait EqualsLaws[A] {
  @ghost
  def lawEqualsReflexive(a: A): {u: Unit with a == a} = ()

  @ghost
  def lawEqualsSymmetric(a1: A, a2: A): {u: Unit with (a1 == a2) ==> (a2 == a1)} = ()

  @ghost
  def lawEqualsTransitive(a1: A, a2: A, a3: A): {u: Unit with (a1 == a2 && a2 == a3) ==> (a1 == a3)} = ()
}
