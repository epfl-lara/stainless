/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package annotation

import scala.annotation.meta._
import scala.annotation.{Annotation, StaticAnnotation}

/** The annotated symbols is not extracted at all. For internal usage only. */
class ignore extends Annotation


/** The annotated function or class' methods are not verified
  * by default (use --functions=... to override this). */
@ignore
class library extends Annotation

/** Apply the "induct" tactic during verification of the annotated function. */
@ignore
class induct extends Annotation

/** Apply the "traceInduct" tactic during verification of the annotated function. */
@ignore
class traceInduct(fun: String) extends Annotation

@ignore
class mkTest extends Annotation

/** Only extract the contracts and replace the annotated function's body with a choose. */
@ignore @field @getter @setter @param
class extern extends Annotation

/** Keeps the annotated definition for GenC, which verification ignores or treats as `@extern`.
  *
  *  - `@ignore @gencVisible`: the definition is removed for verification, but compiled by GenC. On a constructor
  *    parameter, verification removes the field, along with its argument in each construction of the class.
  *  - `@extern @gencVisible`: verification only uses the contract of the function, as for `@extern`, while GenC
  *    compiles its body, which is therefore extracted as any other body.
  *
  * The definitions removed for verification can only be used in other such definitions and in the bodies of
  * `@extern @gencVisible` functions.
  */
@ignore @field @getter @setter @param
class gencVisible extends Annotation

/** Do not generate verification conditions for the annotated function. */
@ignore
class dropVCs extends Annotation

/** Check that the precondition of the annotated function is satisfiable, with an additional
  * verification condition, when Stainless runs with `--sat-precond=annotated`
  * (`--sat-precond=all` checks it for all functions). */
@ignore
class checkSatPrecondition extends Annotation

/** Don't unfold the function's body during verification. */
@ignore
class opaque extends Annotation

/** Denotes the annotated method as an invariant of its class */
@ignore
class invariant extends Annotation

/** Specify that the annotated function is pure, which will be checked. */
@ignore @field @getter @setter @param
class pure extends Annotation

/** Disable overflow checks for sized integer arithmetic operations within the annotated function.
 *  Also disables floating-point NaN and integer cast checks. */
@ignore
class wrapping extends Annotation

/** Inline this function, but only once.
  * This might be useful if one wants to eg. inline a recursive function.
  * Note: A recursive function will not be inlined within itself. */
@ignore
class inlineOnce extends Annotation

/** Add an @inline flag to the invariant generated for this class. */
@ignore
class inlineInvariant extends Annotation

/** Instruct Stainless to partially evaluate calls to the annotated function. */
@ignore
class partialEval extends Annotation

/** Mark this function as expressing a law that must be satisfied
  * by instances or subclasses of the enclosing class.
  */
@ignore
class law extends Annotation

/** Marks a trait that only has laws (`@law` methods): no fields and no other methods.
  * A class that extends it has to satisfy its laws, and is otherwise verified as if it did not extend it:
  * Stainless states the laws in the class and erases the trait, which can therefore only be extended.
  */
@ignore
class lawTrait extends Annotation

/** Used to mark non-sealed classes that must be considered mutable.
  * Can also be used to mark a type parameter T to announce that it can be
  * instantiated with mutable types
  */
@ignore
class mutable extends Annotation

/**
  * Used to mark a class field as mutable, but not observable from the outside. 
  * This field must be private, and read/written only from pure or observationnally pure methods of the class.
  */
@ignore @field @getter @setter @param
class internallyMutable extends Annotation

/** Used to mark a type parameter, an abstract type member or a class whose
  * values are never compared with `==`. A type parameter or type member can
  * then be instantiated or defined with a type that has no well-defined
  * equality, such as `Any`.
  */
@ignore
class noeq extends Annotation

/** Can be used to mark a library function/class/object so that it is not
  * filtered out by the keep objects. Use the command-line option `--keep=g` to
  * keep all objects marked by `@keepFor(g)`
  */
@ignore
class keepFor(g: String) extends Annotation
@ignore
class keep extends Annotation

/**
 * Code annotated with @ghost is removed after stainless extraction.
 *
 * Code that can be annotated with @ghost: classes, method and value definitions, method parameters.
 *
 * See the Stainless specification for details.
 */
@ignore @field @getter @setter @param
class ghost extends StaticAnnotation

@ignore
class erasable extends Annotation

@ignore
class indexedAt(n: BigInt) extends Annotation

@ignore
class template extends Annotation

/**
 * These annotations are used to tag the AnyHeapRef type and its methods
 */
@ignore
class anyHeapRef extends Annotation

@ignore
class refEq extends Annotation
