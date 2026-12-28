/* Copyright 2009-2021 EPFL, Lausanne */

package stainless

import stainless.annotation._
import stainless.lang.StaticChecks._
import stainless.lang.Cell

package object lang {

  // TODO: should be renamed to ghostExpr
  @library
  def ghost[A](@ghost value: => A): Unit = ()

  // A placeholder that SizedADTExtraction replaces, hence its body is not analysed
  @library @extern @pure
  def indexedAt[T](n: BigInt, t: T): T = (??? : T)

  @ignore
  implicit class BooleanDecorations(val underlying: Boolean) {
    /** Ensures that this Boolean is `true`; equivalent to `.ensuring(res => res)`.
      *
      * @deprecated Write lemmas as functions returning `Unit` with the statement in
      *   the postcondition instead, for example
      *   {{{
      *   def lemma(l: List[BigInt]): Unit = {
      *     // proof
      *   }.ensuring(_ => l ++ Nil() == l)
      *   }}}
      *   With `.holds`, the statement is the body of the function, so every caller
      *   has to unfold the body (proof included) to learn the statement, and the
      *   lemma cannot be `@opaque`. Call such a lemma as a statement (`lemma(l)`),
      *   or as `{ lemma(l); true }` where a Boolean is expected.
      */
    @deprecated("write the lemma as a Unit function with the statement in `.ensuring(_ => ...)`", "0.10.6")
    def holds : Boolean = {
      underlying
   }.ensuring {
      (res: Boolean) => res
    }

    /** Ensures that `becauseOfThat` and this Boolean are `true`.
      *
      * @deprecated See [[holds]]: write the lemma as a Unit function with the
      *   statement in the postcondition, and call the proof in its body.
      */
    @deprecated("write the lemma as a Unit function with the statement in `.ensuring(_ => ...)`", "0.10.6")
    def holds(becauseOfThat: Boolean) = {
      underlying
   }.ensuring {
      (res: Boolean) => becauseOfThat && res
    }

    def ==>(that: => Boolean): Boolean = {
      if (underlying) that else true
    }

    // Use this "and" operator instead of `&&` when you want verification conditions to be split
    def &&&(that: => Boolean): Boolean = {
      if (underlying) that else false
    }
  }

  /** The root of Stainless exceptions, which `java.lang.Throwable` and `java.lang.Exception` are extracted as.
    * Its subclasses for the standard Java exceptions are in `JavaExceptions.scala`. */
  @library
  class Exception(msg: String = "") extends Throwable {
    override def getMessage: String = msg
  }

  @library
  def Exception(msg: String): Exception = new Exception(msg)

  // A `Failure` holds an exception, which is compared by reference
  @library @noeq
  sealed abstract class Try[T]{
    def map[U](f: T => U): Try[U] = this match {
      case Success(t) => Success(f(t))
      case Failure(exc: Exception) => Failure(exc)
    }

    inline def flatMap[U](f: T => Try[U]): Try[U] = this match {
      case Success(t) => f(t)
      case Failure(exc: Exception) => Failure(exc)
    }
  }
  @library case class Success[T](t: T) extends Try[T]
  @library case class Failure[T](exc: Exception) extends Try[T]

  /** `body.throwing(pred)` states that `body` may throw the exceptions that satisfy `pred`.
    * The exceptions of a function without a `throwing` clause may not escape it.
    *
    * `pred` takes a `Throwable`, so that it can match on Java exceptions as well, but Stainless extracts
    * `Throwable` as `Exception` (see `JavaExceptions.scala`). */
  @ignore
  implicit class Throwing[T](underlying: => T) {
    def throwing(pred: Throwable => Boolean): T = try {
      underlying
    } catch {
      case e: Throwable =>
        assert(pred(e))
        throw e
    }
  }

  @inline @library def because(b: Boolean) = b

  @ignore def forall[A](p: A => Boolean): Boolean = sys.error("Can't execute quantified proposition")
  @ignore def forall[A,B](p: (A,B) => Boolean): Boolean = sys.error("Can't execute quantified proposition")
  @ignore def forall[A,B,C](p: (A,B,C) => Boolean): Boolean = sys.error("Can't execute quantified proposition")
  @ignore def forall[A,B,C,D](p: (A,B,C,D) => Boolean): Boolean = sys.error("Can't execute quantified proposition")
  @ignore def forall[A,B,C,D,E](p: (A,B,C,D,E) => Boolean): Boolean = sys.error("Can't execute quantified proposition")

  @ignore def choose[A](predicate: A => Boolean): A = sys.error("Can't execute non-deterministic choose")
  @ignore def choose[A,B](predicate: (A,B) => Boolean): (A,B) = sys.error("Can't execute non-deterministic choose")
  @ignore def choose[A,B,C](predicate: (A,B,C) => Boolean): (A,B,C) = sys.error("Can't execute non-deterministic choose")
  @ignore def choose[A,B,C,D](predicate: (A,B,C,D) => Boolean): (A,B,C,D) = sys.error("Can't execute non-deterministic choose")
  @ignore def choose[A,B,C,D,E](predicate: (A,B,C,D,E) => Boolean): (A,B,C,D,E) = sys.error("Can't execute non-deterministic choose")

  @ignore def decreases(@ghost r1: => Any): Unit = ()
  @ignore def decreases(@ghost r1: => Any, @ghost r2: => Any): Unit = ()
  @ignore def decreases(@ghost r1: => Any, @ghost r2: => Any, @ghost r3: => Any): Unit = ()
  @ignore def decreases(@ghost r1: => Any, @ghost r2: => Any, @ghost r3: => Any, @ghost r4: => Any): Unit = ()
  @ignore def decreases(@ghost r1: => Any, @ghost r2: => Any, @ghost r3: => Any, @ghost r4: => Any, @ghost r5: => Any): Unit = ()

  /** Gives a witness that the precondition of the enclosing function is satisfiable: `call` is a call
   *  to this function, possibly preceded by `val` definitions in a block, e.g.
   *  {{{
   *  def f(x: BigInt): BigInt = {
   *    require(x >= 0)
   *    requireWitness(f(2))
   *    2 * x
   *  }.ensuring(res => res == 2 * x)
   *  }}}
   *  Stainless checks that the arguments of the call satisfy the precondition of the function.
   *  The call is not part of the body: it is never evaluated. */
  @ignore def requireWitness[T](@ghost call: => T): Unit = ()

  @ignore
  implicit class WhileDecorations(val u: Unit) {
    def invariant(x: Boolean): Unit = {
      require(x)
      u
    }

    def noReturnInvariant(x: Boolean): Unit = {
      require(x)
      u
    }

    def inline: Unit = { }
    def opaque: Unit = { }
  }

  @ignore
  def error[T](reason: java.lang.String): T = sys.error(reason)

  @ignore
  def old[T](value: T): T = value

  @ignore @ghost
  def snapshot[T](value: T): T = value

  /** The body of an abstract method that has a specification:
    *
    * {{{
    * abstract class Shape {
    *   def area: BigInt = { AbstractMethodBody[BigInt]() }.ensuring(_ >= 0)
    * }
    * }}}
    *
    * It can only be the body of a method of an abstract class or of a trait. Stainless checks that
    * the concrete subclasses override such a method, and that it is not called through `super`, so
    * that it never runs. Use `???` for the code that is not written yet: Stainless then requires it
    * to be unreachable.
    */
  @ignore
  def AbstractMethodBody[T](): T = throw new NotImplementedError("the body of an abstract method")

  /** @note for internal and testing use only */
  @ignore
  def freshCopy[T](value: T): T = (??? : T)

  @library
  @partialEval
  def partialEval[A](x: A): A = x

  // TODO: put into a separate object
  @ignore
  implicit class Passes[A, B](io: (A, B)) {
    val (in, out) = io

    @ignore
    def passes(tests: A => B): Boolean = try {
      tests(in) == out
    } catch {
      case _ : MatchError => true
    }
  }

  @library
  implicit class StringDecorations(val underlying: String) {
    @ignore @inline
    def bigLength() = BigInt(underlying.length)
    @ignore @inline
    def bigSubstring(start: BigInt): String = underlying.substring(start.toInt)
    @ignore @inline
    def bigSubstring(start: BigInt, end: BigInt): String = underlying.substring(start.toInt, end.toInt)
  }

  @ignore
  object BigInt {
    def apply(b: Int): scala.math.BigInt = scala.math.BigInt(b)
    def apply(b: Long): scala.math.BigInt = scala.math.BigInt(b)
    def apply(b: String): scala.math.BigInt = scala.math.BigInt(b)

    def unapply(b: scala.math.BigInt): scala.Option[Int] = {
      if(b >= Integer.MIN_VALUE && b <= Integer.MAX_VALUE) {
        scala.Some(b.intValue)
      } else {
        scala.None
      }
    }
  }

  @library
  def tupleToString[A, B](t: (A, B), mid: String, f: A => String, g: B => String) = {
    f(t._1) + mid + g(t._2)
  }

  @extern @library
  def print(x: String): Unit = {
    scala.Predef.print(x)
  }

  @library
  def specialize[T](call: T): T = call

  @library
  def inline[T](call: T): T = call

  // typically used when `call` invokes an `opaque` function
  // this adds an equality between the call, and the inlined call
  @library
  def unfold[T](call: T): Unit = ()

  @ignore @library
  implicit class ArrayUpdating[T](a: Array[T]) {
    def updated(index: Int, value: T): Array[T] = {
      val res = a.clone
      res(index) = value
      res
    }
  }

  @ignore @library
  def swap[@mutable T](a1: Array[T], i1: Int, a2: Array[T], i2: Int): Unit = {
    require(
      0 <= i1 && i1 < a1.length &&
      0 <= i2 && i2 < a2.length
    )
    val t = a1(i1)
    a1(i1) = a2(i2)
    a2(i2) = t
  }

  @ignore @library
    def swap[@mutable T](c1: Cell[T], c2: Cell[T]): Unit = {
      val t = c2.v
      c2.v = c1.v
      c1.v = t
  }

  @ignore
  implicit final class WrappedDouble(d: Double) extends AnyVal {
    def isNaN: Boolean = java.lang.Double.isNaN(d)
    def isInfinity: Boolean = java.lang.Double.isInfinite(d)
    def isInfinite: Boolean = java.lang.Double.isInfinite(d)
    def isPosInfinity: Boolean = d == Double.PositiveInfinity
    def isNegInfinity: Boolean = d == Double.NegativeInfinity
    def isFinite: Boolean = java.lang.Double.isFinite(d)
    def isPositive: Boolean = d > 0d || d.equals(+0d)
    def isNegative: Boolean = d < 0d || d.equals(-0d)
    def isZero: Boolean = d == 0d
    def equiv(that: Double): Boolean = java.lang.Double.compare(d, that) == 0
    def toDegrees: Double = scala.math.toDegrees(d)
    def toRadians: Double = scala.math.toRadians(d)
  }

  @ignore
  implicit final class WrappedFloat(f: Float) extends AnyVal {
    def isNaN: Boolean = java.lang.Float.isNaN(f)
    def isInfinity: Boolean = java.lang.Float.isInfinite(f)
    def isInfinite: Boolean = java.lang.Float.isInfinite(f)
    def isPosInfinity: Boolean = f == Float.PositiveInfinity
    def isNegInfinity: Boolean = f == Float.NegativeInfinity
    def isFinite: Boolean = java.lang.Float.isFinite(f)
    def isPositive: Boolean = f > 0f || f.equals(+0f)
    def isNegative: Boolean = f < 0f || f.equals(-0f)
    def isZero: Boolean = f == 0f
    def equiv(that: Float): Boolean = java.lang.Float.compare(f, that) == 0
    def toDegrees: Float = scala.math.toDegrees(f.toDouble).toFloat
    def toRadians: Float = scala.math.toRadians(f.toDouble).toFloat
  }

  val IntMaxValue: BigInt = BigInt(2147483647)
  // This type can be used to represent Array indices for example
  type UInt31 = {v: BigInt with 0 <= v && v <= IntMaxValue} 

  // This --full-imperative stuff should perhaps move to a separate object.

  @extern @library @mutable @anyHeapRef
  trait AnyHeapRef {
    @refEq
    def refEq(that: AnyHeapRef): Boolean = true
  }

  @library
  implicit class HeapRefSetDecorations[T <: AnyHeapRef](val objs: Set[T]) {
    @extern @library
    def asRefs: Set[AnyHeapRef] = ???
  }

  @ignore
  def reads(@ghost objs: Set[AnyHeapRef]): Unit = ()

  @ignore
  def modifies(@ghost objs: Set[AnyHeapRef]): Unit = ()

  @extern @library
  def objectId[T <: AnyHeapRef](x: T): BigInt = ???

  /**
  * Used to mark functions observationally equivalent to a reference function: `ensuring(sameAs(f(args)))`
  * states that the function returns the same result as `f(args)`, and has the same effects on its parameters.
  * The argument must be a call to a top-level function `f`, which may be pure or have effects on its arguments.
  * Besides these effects, the observationally equivalent function may only modify internally mutable fields.
  *
  * @param v the call to the reference function
  */
  @ghost @library @pure @inlineOnce
  def sameAs[B](v: B): B => Boolean = {
    (res: B) => res == v
  }


  @library
  case class Heap(/*opaque*/) {
    // Evaluates a value expression in the given heap.
    // Caveat: Reads and modifies clauses are currently unchecked in the value expression.
    @extern @library
    def eval[T](value: T): T = ???
  }

  object Heap {
    // Returns a snapshot of the current heap.
    @extern @library
    def get: Heap = ???

    // Returns whether two heaps are equal on all the given objects.
    @extern @library
    def unchanged(objs: Set[AnyHeapRef], h0: Heap, h1: Heap): Boolean =
      /* objs.mapMerge(h1, h0) == h0 */ ???
  }

}
