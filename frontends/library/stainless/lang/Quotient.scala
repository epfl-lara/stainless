/* Copyright 2009-2026 EPFL, Lausanne */

package stainless.lang

import stainless.annotation._

import scala.reflect.ClassTag

/** A class whose `==` is the equivalence `eqv`, which may relate values with different
  * representations, such as a map compared by its bindings whatever its shape.
  *
  * Stainless doesn't see this trait as a parent of the class. It flags the class and checks that:
  *  - `eqv` is reflexive, symmetric and transitive;
  *  - `eqvHash` gives equal hashes to equivalent values;
  *  - every public method gives equal results on equivalent receivers (its congruence law), and so does the
  *    constructor of a subclass that takes values of the class. The precondition of the method and the
  *    invariant of the subclass must hold of equivalent values as well.
  *
  * When Stainless cannot prove a law on its own, the user proves it:
  *  - the laws of `eqv` are the methods `eqvReflexive`, `eqvSymmetric` and `eqvTransitive` below,
  *    whose default is the property: an override is a proof, which must return `true` and may call
  *    the default with `super`;
  *  - the congruence law of a method `m` is proved by a method `congruence_m`, with the parameters of
  *    the law (`that`, then those of `m`, a copy following each parameter of the class), whose body is
  *    the proof. The law of the constructor of a subclass `S` is proved by a method `congruence_S` of `S`,
  *    with a parameter for each field of `S` that is a value of the class: the equivalent value that replaces it.
  * A proof may have a precondition, which must follow from the law's.
  *
  * Outside the class, its methods and its companion object, a value of the class is opaque: Stainless
  * compares it with `eqv`, also as an element of a `Set` or a `Bag` and as a key of a `Map`, and it
  * rejects reading its fields, copying it, matching on its constructors and testing its type. All its values have
  * the same size there, so `decreases` needs a method of the class to measure them. Inside them, its
  * values are representations: comparing them with `==`, or using them in a `Set`, a `Bag` or as
  * keys of a `Map`, is rejected there, as it would compare them structurally while `==` calls `eqv`.
  *
  * At runtime, `equals` and `hashCode` call `eqv` and `eqvHash`, which no class overrides.
  */
@ignore
trait Quotient[Self <: Quotient[Self]](using ClassTag[Self]) { this: Self =>
  def eqv(that: Self): Boolean
  def eqvHash: Int

  /** The laws of `eqv`, which Stainless checks for each quotient. Override one to prove it: the override must
    * return `true`, and it may call the default with `super`. */
  def eqvReflexive: Boolean = eqv(this)
  def eqvSymmetric(that: Self): Boolean = eqv(that) == that.eqv(this)
  def eqvTransitive(b: Self, c: Self): Boolean = !(eqv(b) && b.eqv(c)) || eqv(c)

  final override def equals(that: Any): Boolean = that match {
    case t: Self => eqv(t)
    case _ => false
  }
  final override def hashCode(): Int = eqvHash
}
