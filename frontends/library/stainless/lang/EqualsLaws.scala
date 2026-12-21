/* Copyright 2009-2025 EPFL, Lausanne */

package stainless.lang

import stainless.annotation._

/** States that the `equals` of `A` is an equivalence relation.
  *
  * A class `C` that overrides `equals` extends `EqualsLaws[C]`. Stainless then checks the three laws for the
  * `equals` of `C`. When it cannot prove one alone, the class gives the proof by overriding the law:
  *
  * {{{
  * override def lawEqualsSymmetric(a1: C, a2: C): Boolean = { proof(a1, a2); true }
  * }}}
  *
  * The trait only has laws (it is `@lawTrait`): Stainless verifies the class as if it did not extend it.
  */
@library @lawTrait
trait EqualsLaws[A] {
  @law @ghost
  def lawEqualsReflexive(a: A): Boolean = a == a

  @law @ghost
  def lawEqualsSymmetric(a1: A, a2: A): Boolean = (a1 == a2) ==> (a2 == a1)

  @law @ghost
  def lawEqualsTransitive(a1: A, a2: A, a3: A): Boolean = (a1 == a2 && a2 == a3) ==> (a1 == a3)
}
