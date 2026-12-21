  .. _verifiablescala:

Verifiable Scala
================

The input to Stainless is a purely functional **subset** of `Scala
<http://www.scala-lang.org/>`_, which we call
**Verifiable Scala**. Constructs specific for Stainless are defined inside
Stainless's libraries in package `stainless` and its subpackages.
Stainless invokes standard `scalac` compiler on the input file, then
performs additional checks to ensure that the given program
belongs to Verifiable Scala.

Verifiable Scala supports two kinds of top-level declarations:

1. Algebraic Data Type (ADT) definitions in the form of an
   abstract class and case classes/objects

.. code-block:: scala

  abstract class MyList
  case object MyEmpty extends MyList
  case class MyCons(elem: BigInt, rest: MyList) extends MyList

2. Objects/modules, for grouping classes and functions

.. code-block:: scala

  object Specs {
     def increment(a: BigInt): BigInt = {
        a + 1
     }

     case class Identifier(id: BigInt)
  }

Booleans
--------

Booleans are used to express truth conditions in Stainless.
Unlike some proof assistants, there is no separation
at the type level between
Boolean values and the truth conditions of conjectures
and theorems.

Typical propositional operations are available using Scala
notation, along
with a new shorthand for implication. The `if` expression
is also present.

.. code-block:: scala

  a && b
  a || b
  a == b
  !a
  a ==> b // Stainless syntax for boolean implication

Stainless uses short-circuit interpretation of `&&`, `||`, and `==>`,
which evaluates the second argument only when needed:

.. code-block:: scala

  a && b  === if (a) b else false

  a || b  === if (a) true else b

  a ==> b === if (a) b else true

This aspect is important because of:

1. evaluation of expressions, which is kept compatible with Scala

2. verification condition generation for safety: arguments of Boolean operations
may be operations with preconditions; these preconditions apply only in case
that the corresponding argument is evaluated.

3. termination checking, which takes into account that only one of the paths in an if expression is evaluated for a given truth value of the condition.

.. _adts:

Algebraic Data Types
--------------------

Abstract Classes
****************

ADT roots need to be defined as abstract, unless the ADT is defined with only one case class/object. Unlike in Scala, abstract classes cannot define fields or constructor arguments.

.. code-block:: scala

  abstract class MyType

An abstract class can be extended by other abstract classes.

Case Classes
************

The abstract root can also be extended by a case-class, defining several fields:

.. code-block:: scala

  case class MyCase1(f: Type, f2: MyType) extends MyType
  case class MyCase2(f: Int) extends MyType

.. note::
  You can also define single case-class, for Tuple-like structures.

You can add invariants to case classes using a ``require`` clause, as follows:

.. code-block:: scala

  case class Positive(value: BigInt = 0) {
    require(value >= 0)
  }

For classes without type parameters, when all fields have a default value, Stainless generates a
verification condition to check that the default instance respects the invariant. In this example,
the verification condition will be seen as coming from an internal function called
``PositiveRequireForDefault``.

.. note::

  Invariants are only allowed to refer to fields of their class, and
  cannot call any methods on ``this`` (but calls to methods on their
  fields are allowed).

Case Objects
************

It is also possible to defined case objects, without fields:

.. code-block:: scala

  case object BaseCase extends MyType

Value Classes
*************

One can define a value class just like in standard Scala,
by extending the ``AnyVal`` class.

.. code-block:: scala

  case class Positive(value: BigInt) extends AnyVal {
    @invariant
    def isPositive: Boolean = value >= 0
  }

In the code block above, we also specify an invariant of the value
class, using the ``@invariant`` annotation. Such invariants are
subsequently lifted into a refinement type of the underlying type.

.. note::

   Same remark as above: invariants are only allowed to refer to fields of their class.

Generics
--------

Stainless supports type parameters for classes and functions.

.. code-block:: scala

  object Test {
    abstract class List[T]
    case class Cons[T](hd: T, tl: List[T]) extends List[T]
    case class Nil[T]() extends List[T]

    def contains[T](l: List[T], el: T) = { ... }
  }


.. note::
  Type parameters can also be marked as co- or contra-variant, eg.

  .. code-block:: scala

    abstract class List[+T]
    case class Cons[T](hd: T, tl: List[T]) extends List[T]
    case object Nil extends List[Nothing]

Equality
--------

Stainless compares values structurally with ``==``. This section
describes the values that can be compared, which are the ones for which
this agrees with the result of ``==`` on the JVM.

Equality Types and ``@noeq``
****************************

On the JVM, ``==`` between two values of static type ``Any`` compares
boxed numbers by value across numeric types, and compares boxed
floating-point numbers with IEEE semantics:

.. code-block:: scala

  val a: Any = (5: Byte)
  val b: Any = 5
  a == b // true on the JVM

Stainless encodes values of type ``Any`` with a structural equality in
which values of different types are never equal, so it would prove
``a != b`` and could therefore prove properties that do not hold at
runtime.

Stainless rejects programs in which an equality may compare values of
type ``Any``, directly or through the fields of a class, the components
of a tuple or the elements of a collection. Type parameters and abstract
type members are *equality types* by default: their values can be
compared with ``==``, and in exchange they can only be instantiated with
types that do not contain ``Any``. The ``@noeq`` annotation lifts this
restriction for a type parameter or type member whose values are never
compared, in the same way as ``@mutable`` allows mutable type arguments:

* ``==``, literal patterns, the elements of ``Set`` and ``Bag`` and the
  keys of ``Map`` cannot involve a type that contains ``Any`` or a
  ``@noeq`` type parameter, type member or class (see the next sections);
* a type parameter that is not ``@noeq`` (as ``T`` in
  ``def same[T](x: T, y: T) = x == y`` or in ``List[T]``) cannot be
  instantiated with such a type, and an abstract type member that is not
  ``@noeq`` cannot be defined as such a type;
* a method overriding a method with a ``@noeq`` type parameter must
  annotate the parameter as well.

As ``Any`` is also a mutable type for Stainless, a type parameter must be
both ``@noeq`` and ``@mutable`` to be instantiated with ``Any``:

.. code-block:: scala

  def first[@noeq @mutable T](x: T, y: T): T = x

  def test = first[Any](1, 2L) // ok: the values are not compared

Values of type ``Any`` remain supported as long as they are not
compared, for instance with ``isInstanceOf`` and pattern matching on
types. To compare such values, narrow them to a concrete type first.

``@noeq`` Classes
*****************

A class can be annotated ``@noeq`` as well, when its values are never
compared: it is then treated like ``Any`` in the rules above. The
annotation spreads to the classes that would compare it: a class with a
field of a ``@noeq`` type (``Any``, a float, an array, a ``@noeq`` type
parameter or a ``@noeq`` class) is ``@noeq`` too. So
``Cell[@mutable @noeq T](var v: T)`` is ``@noeq``: comparing two cells
would compare their contents. The fields of a ``@noeq`` class can still
be compared.

``@noeq`` is inherited: all the descendants of a ``@noeq`` class or
trait are ``@noeq``. It does not travel up the hierarchy: as a value of
a class may be an instance of one of its descendants, a ``@noeq`` class
cannot extend a class or trait that is not ``@noeq``, and the parent
must be annotated. Whether the values of a hierarchy can be compared is
thus decided where the hierarchy is declared:

.. code-block:: scala

  @noeq sealed abstract class Resource
  case class File(fd: BigInt) extends Resource

  sealed abstract class Shape
  case class Circle(r: BigInt) extends Shape
  case class Tagged(tag: Any) extends Shape // rejected: Shape is not @noeq

  def test(r: Resource, f: File, c: Circle) =
    r == r                 // rejected: Resource is @noeq
    f == f                 // rejected: File inherits @noeq
    f.fd == f.fd           // ok: compares the fields
    Set(r)                 // rejected: the elements of a Set are compared
    c == c                 // ok

Arrays and Classes Compared by Reference
****************************************

For the same reason, a disagreement with the JVM, ``==`` is rejected on
the values that the JVM compares by reference while Stainless compares
their contents: arrays, and the instances of a class that is not a case
class. Arrays and such classes are treated like ``Any`` in the rules
above, also when they are fields of a compared case class. The elements
of an array can still be compared, and a class with member classes is
exempt: Stainless gives its instances an identity, which ``==`` compares
too.

.. code-block:: scala

  case class Buffer(data: Array[Int], size: Int)

  def test(a: Array[Int], b: Buffer) =
    a(0) == a(0)           // ok: compares the elements
    a == a.clone()         // rejected: false on the JVM
    b == Buffer(b.data.clone(), b.size) // rejected: compares the field data
    Cell(a)                // ok: the type parameter of Cell is @noeq

Classes That Override ``equals``
********************************

A class that is not a case class can define its own equality by
overriding ``equals(that: Any)``. As on the JVM, ``==`` on its values
calls this method, and ``!=`` is its negation, also in specifications and
in ghost code:

.. code-block:: scala

  class Rational(val n: BigInt, val d: BigInt) extends EqualsLaws[Rational] {
    require(d > 0)

    override def equals(that: Any): Boolean = that match {
      case r: Rational => n * r.d == r.n * d
      case _ => false
    }
  }

  def test = {
    assert(new Rational(1, 2) == new Rational(2, 4)) // calls equals
    assert(new Rational(1, 2) != new Rational(1, 3))
  }

``a == b`` is the method call ``a.equals(b)``, chosen from the class of
``a``, and it is verified like any other call: the body of ``equals`` is
unfolded, unless the method is ``@opaque`` or ``@extern``, in which case
only its postcondition is known. As ``equals`` is not the equality of the
solver, ``a == b`` does not let Stainless replace ``a`` by ``b``.

A case class cannot override ``equals``, nor extend a class that does, as
it would inherit it: the values of case classes are always compared
structurally, by ``==``, by patterns and by the solver. The subclasses of
a class that overrides ``equals`` are therefore classes that are not case
classes.

A class that overrides ``equals`` must state that it is an equivalence
relation on its values, by extending ``stainless.lang.EqualsLaws`` at its
own type. This trait holds three :doc:`laws <laws>`, which Stainless
checks for the ``equals`` of the class:

.. code-block:: scala

  @lawTrait
  trait EqualsLaws[A] {
    @law @ghost
    def lawEqualsReflexive(a: A): Boolean = a == a

    @law @ghost
    def lawEqualsSymmetric(a1: A, a2: A): Boolean = (a1 == a2) ==> (a2 == a1)

    @law @ghost
    def lawEqualsTransitive(a1: A, a2: A, a3: A): Boolean = (a1 == a2 && a2 == a3) ==> (a1 == a3)
  }

When the solver does not prove one of them alone, the class overrides the
law to give its proof, as for any law:

.. code-block:: scala

  class ListSet[A](val list: List[A]) extends EqualsLaws[ListSet[A]] {
    override def equals(that: Any): Boolean = that match {
      case s: ListSet[A] @unchecked => list.content == s.list.content
      case _ => false
    }

    @ghost
    override def lawEqualsReflexive(a: ListSet[A]): Boolean = {
      lemmaIsListOf(a.list)
      true
    }
  }

The laws are also lemmas: ``a.lawEqualsTransitive(a, b, c)``, in ghost
code, gives that ``a == c`` follows from ``a == b`` and ``b == c``.

``EqualsLaws`` only holds laws (see :ref:`law traits <lawtraits>`),
so extending it does not change how the class is verified. The subclasses
of a class that extends it share its ``equals`` laws, which are stated
for all the values of the class.

With the option ``--equals-laws=false``, a class that overrides ``equals``
does not have to extend ``EqualsLaws``. The option is on by default, like
``--strict-arithmetic``.

An ``equals(that: Any)`` method is implicitly ``@pure``: Stainless rejects
it if it has side effects. If it is ``@extern``, it is assumed to have none.

This only applies to a ``==`` whose left operand is of such a class. The
class is still treated like ``Any`` in the rules above wherever values
are compared structurally: as a field of a compared case class, in a
compared tuple, as an element of a ``Set`` or a key of a ``Map``, or as
the argument of a type parameter that is not ``@noeq``. As ``@noeq`` is
inherited and does not travel up the hierarchy, the parents of a class
that overrides ``equals`` must be annotated ``@noeq``, unless the
override is in the parent itself.

.. code-block:: scala

  case class Holder(r: Rational)

  def test(r: Rational, h: Holder) = {
    r == r                 // ok: calls Rational.equals
    h == h                 // rejected: compares the field r structurally
    (r, 1) == (r, 1)       // rejected: compares the component structurally
    Set(r)                 // rejected: the elements of a Set are compared
    List(r).contains(r)    // rejected: the type parameter of List is not @noeq
  }

Floating-Point Numbers
**********************

``Float`` and ``Double`` are treated like ``Any`` in the rules above as
well. A ``==`` between two floats is the IEEE comparison, on the JVM and
for Stainless. But a float that is passed for a type parameter, stored
in a collection or held by a compared class or tuple is boxed on the
JVM, and boxed floats compare differently: ``0.0`` equals ``-0.0``, and
a boxed NaN equals itself but no other boxed NaN, so the result does not
only depend on the values. Stainless does not model this:

.. code-block:: scala

  def same[T](x: T, y: T): Boolean = x == y

  case class P(d: Double)

  def test(d: Double) =
    d == d                 // ok: false if d is NaN
    same(d, d)             // rejected: T is an equality type
    P(d) == P(d)           // rejected: compares the field d
    List(d).contains(d)    // rejected: List[Double]
    d match { case 0.0 => true; case _ => false } // rejected: use `d == 0.0`

A float can still be passed for a ``@noeq`` type parameter, and the
``equiv`` method compares two floats structurally (NaN is equivalent to
itself, and ``0.0`` is not equivalent to ``-0.0``).

``Array``, ``Float`` and ``Double`` thus behave as if they were
annotated ``@noeq``, except that two floats can be compared directly.

Methods
-------

You can define methods in classes.

.. code-block:: scala

  abstract class List[T] {
    def contains(e: T) = { .. }
  }

  case class Cons[T](hd: T, tl: List[T]) extends List[T]
  case object Nil extends List[Nothing]

  def test(a: List[Int]) = a.contains(42)

It is possible to define abstract methods in abstract classes and implement them in case classes.
Multiple layers of inheritance are allowed, as is the ability to override concrete methods.

.. code-block:: scala

  abstract class A {
    def x(a: Int): Int
  }

  abstract class B extends A {
    def x(a: Int) = {
      require(a > 0)
      42
   }.ensuring { _ >= 0 }
  }

  case class C(c: Int) extends B {
    override def x(i: Int) = {
      require(i >= 0)
      if (i == 0) 0
      else c + x(i-1)
   }.ensuring( _ == c * i )
  }

  case class D() extends B

It is also possible to call methods of a superclass with the ``super`` keyword.

.. code-block:: scala

  sealed abstract class Base {
    def double(x: BigInt): BigInt = x * 2
  }

  case class Override() extends Base {
    override def double(x: BigInt): BigInt = {
      super.double(x + 1) + 42
    }
  }

Abstract methods may have contracts in terms of pre- and postconditions. The
syntax uses ``AbstractMethodBody()`` from ``stainless.lang`` and is as follows:

.. code-block:: scala

  abstract class Set[T] {
    def contains[T](t: T): Boolean

    def add[T](t: T): Set[T] = {
      require(!this.contains(t))
      AbstractMethodBody[Set[T]]()
   }.ensuring(res => res.contains(t))
  }

``AbstractMethodBody()`` can only be the body of a method of an abstract class or
of a trait. Stainless rejects the concrete classes that do not implement such a
method, as well as the calls to it through ``super``, so that it never runs.

A missing implementation ``???``, on the other hand, throws an exception when
Scala evaluates it. Stainless treats it as ``assert(false)`` wherever it is
written, ghost code included: it generates a verification condition stating that
the ``???`` is unreachable. Only the bodies of ``@extern`` definitions, which
Stainless does not analyse, are exempt.

You can then extend such abstract classes by concrete implementations, and
Stainless will generate verification conditions to make sure that the
implementation respects the specification.

You can also add implementations and assume that they are correct with respect
to the specification of the abstract class, without having Stainless check the
specification (e.g. if you want to use existing Scala data-structures inside).
In that case, mark the concrete class with ``@extern`` (see Section :doc:`wrap`
for more info on ``@extern``) or place the concrete implementation in files
which are not inspected by Stainless (see e.g.
https://github.com/epfl-lara/stainless-project.g8 for an example of how to setup
such a hybrid project).


Copy Method
***********

The ``copy`` method of classes with immutable fields is extracted as well,
and ensures that the class invariant (if any) is maintained by requiring it
to be satisfied as a precondition.

.. code-block:: scala

  case class Foo(x: BigInt) {
    require(x > 0)
  }

  def prop(foo: Foo, y: BigInt) = {
    require(y > 1)
    foo.copy(x = y)
  }

.. note::
  The example above would not verify without the precondition in function ``prop``,
  as ``Foo`` require its field ``x`` to be positive.


Initialization
**************

In Verifiable Scala, initialization of ``val``'s  may not have future or self-references:

.. code-block:: scala

  object Initialization {
    case class C(x: BigInt) {
      val y = x       // ok
      val z = y + x   // ok
      val a = b       // Error: "because field `a` can only refer to previous fields, not to `b`"
      val b = z + y   // ok
    }
  }


Overriding
**********

Stainless supports overriding methods with some constraints:
* A ``val`` in an abstract class can only be overridden by a concrete class parameter.
* Methods and ``lazy val``s in abstract classes can be overridden by concrete methods or
``lazy val``'s (interchangably), or by a concrete class parameter, but not by
a ``val``.

Here are a few examples that are rejected by Stainless:

.. code-block:: scala

  object BadOverride1 {
    sealed abstract class Abs {
      require(x != 0)
      val x: Int
    }

    // Error: "Abstract values `x` must be overridden with fields in concrete subclass"
    case class AbsInvalid() extends Abs {
      def x: Int = 1
    }
  }

.. code-block:: scala

  object BadOverride2 {
    sealed abstract class Abs {
      val y: Int
    }

    // Error: "Abstract values `y` must be overridden with fields in concrete subclass"
    case class AbsInvalid() extends Abs {
      val y: Int = 2
    }
  }

.. code-block:: scala

  object BadOverride3 {
    sealed abstract class AAA {
      def f: BigInt
    }

    // Error: "Class BBB does not implement the abstract methods BadOverride3.AAA.f
    //         with a method, a lazy val, or a constructor parameter"
    case class BBB() extends AAA {
      val f: BigInt = 0
    }
  }


Default Parameters
******************

Functions and methods can have default values for their parameters.

.. code-block:: scala

  def test(x: Int = 21): Int = x * 2

  assert(test() == 42) // valid



Type Definitions
----------------

Type Aliases
************

Type aliases can be defined the usual way:

.. code-block:: scala

   object testcase {
     type Identifier = String

     def newIdentifier: Identifier = /* returns a String */
   }

Type aliases can also have one or more type parameters:

.. code-block:: scala

   type Collection[A] = List[A]

   def singleton[A](x: A): Collection[A] = List(x)

Type Members
************

Much like classes can have field members and method members, they can also
define type members. Much like other members, those can also be declared
abstract within an abstract class and overridden in implementations:

.. code-block:: scala

  case class Grass()

  abstract class Animal {
    type Food
    val happy: Boolean
    def eat(food: Food): Animal
  }

  case class Cow(happy: Boolean) extends Animal {
    type Food = Grass
    def eat(g: Grass): Cow = Cow(happy = true)
  }

Note: Like regular type aliases, type members can also have one or more type parameters.

Type members then give rise to path-dependent types, where the type of a variable
can depend on another variable, by selecting a type member on the latter:

.. code-block:: scala

  //                             Path-dependent type
  //                                 vvvvvvvvvvv
  def giveFood(animal: Animal)(food: animal.Food): Animal = {
    animal.eat(food)
  }

  def test = {
    val cow1 = Cow(false)
    val cow2 = giveFood(cow1)(Grass())
    assert(cow2.happy) // VALID
  }

Specifications
--------------

Stainless supports three kinds of specifications to functions and methods:

Preconditions
*************

Preconditions constraint the argument and is expressed using `require`. It should hold for all calls to the function.

.. code-block:: scala

  def foo(a: Int, b: Int) = {
    require(a > b)
    ...
  }

Postconditions
**************

Postconditions constraint the resulting value, and is expressed using `ensuring`:

.. code-block:: scala

  def foo(a: Int): Int = {
    a + 1
 }.ensuring { res => res > a }

Body Assertions
***************

Assertions constrain intermediate expressions within the body of a function.

.. code-block:: scala

  def foo(a: Int): Int = {
    val b = -a
    assert(a >= 0 || b >= 0, "This will fail for -2^31")
    a + 1
  }

The error description (last argument of ``assert``) is optional.

Expressions
-----------

Stainless supports most purely-functional Scala expressions:

Pattern matching
****************

.. code-block:: scala

  expr match {
    // Simple (nested) patterns:
    case CaseClass( .. , .. , ..) => ...
    case v @ CaseClass( .. , .. , ..) => ...
    case v : CaseClass => ...
    case (t1, t2) => ...
    case 42 => ...
    case _ => ...

    // can also be guarded, e.g.
    case CaseClass(a, b, c) if a > b => ...
  }

Custom pattern matching with ``unapply`` methods are also supported:

.. code-block:: scala

  object :: {
    def unapply[A](l: List[A]): Option[(A, List[A])] = l match {
      case Nil() => None()
      case Cons(x, xs) => Some((x, xs))
    }
  }

  def empty[A](l: List[A]) = l match {
    case x :: xs => false
    case Nil() => true
  }

Values
******

.. code-block:: scala

  val x = ...

  val (x, y) = ...

  val Cons(h, _) = ...

.. note::
  The latter two cases are actually syntactic sugar for pattern matching with one case.


Inner Functions
***************

.. code-block:: scala

  def foo(x: Int) = {
    val y = x + 1
    def bar(z: Int) = {
       z + y
    }
    bar(42)
  }


Local and Anonymous Classes
***************************

Functions and methods can declare local classes, which can close over
the fields of the enclosing class, as well as the parameters of the enclosing
function or method.

.. code-block:: scala

  abstract class Foo {
    def bar: Int
  }

  def makeFoo(x: Int): Foo = {
    case class Local() extends Foo {
      def bar: Int = x
    }
    Local()
  }

.. note:: Functions and methods which return an instance of a local class
          must have an explicit return type, which will typically be that of the parent class.
          Otherwise, a structural type will be inferred by the Scala compiler, and those are
          currently unsupported.

Anonymous classes with an explicit parent are supported as well:

.. code-block:: scala

  abstract class Foo {
    def bar: Int
  }

  def makeFoo(x: Int): Foo = new Foo {
    def bar: Int = x
  }

.. note:: Anonymous classes cannot declare more public members than their parent class,
          ie. the following is not supported:

.. code-block:: scala

  abstract class Foo {
    def bar: Int
  }

  def makeFoo(x: Int): Foo = new Foo {
    def bar: Int = x
    def hi: String = "Hello, world"
  }

Predefined Types
----------------

TupleX
******

.. code-block:: scala

  val x = (1,2,3)
  val y = 1 -> 2 // alternative Scala syntax for Tuple2
  x._1 // == 1


Int
***

.. code-block:: scala

  a + b
  a - b
  -a
  a * b
  a / b
  a % b // a modulo b
  a < b
  a <= b
  a > b
  a >= b
  a == b

.. note::
 Integers are treated as 32bits integers and are subject to overflows.

BigInt
******

.. code-block:: scala

  val a = BigInt(2)
  val b = BigInt(3)

  -a
  a + b
  a - b
  a * b
  a / b
  a % b // a modulo b
  a < b
  a > b
  a <= b
  a >= b
  a == b

.. note::
  BigInt are mathematical integers (arbitrary size, no overflows).

An ``Int`` or a ``Long`` converts to the ``BigInt`` of the same value, explicitly with ``BigInt(x)`` or
through Scala's implicit conversion (``val b: BigInt = x``). Other arguments of ``BigInt(...)`` must be
literals.

Real
****

``Real`` represents the mathematical real numbers (different from floating points). It is an
extension to Scala which is meant to write programs closer to their true semantics.

.. code-block:: scala

  val a: Real = Real(2)
  val b: Real = Real(3, 5) // 3/5

  -a
  a + b
  a - b
  a * b
  a / b
  a < b
  a > b
  a <= b
  a >= b
  a == b

.. note::
  Real have infinite precision, which means their properties differ from ``Double``.
  For example, the following holds:

  .. code-block:: scala

    def associativity(x: Real, y: Real, z: Real): Unit = {
      ()
    }.ensuring(_ => (x + y) + z == x + (y + z))

  While it does not hold with floating point arithmetic.


Set
***

.. code-block:: scala

  import stainless.lang.Set // Required to have support for Sets

  val s1 = Set(1,2,3,1)
  val s2 = Set[Int]()

  s1 ++ s2 // Set union
  s1 & s2  // Set intersection
  s1 -- s2 // Set difference
  s1 subsetOf s2
  s1 contains 42


Functional Array
****************

.. code-block:: scala

  val a = Array(1,2,3)

  a(index)
  a.updated(index, value)
  a.length


Map
***

.. code-block:: scala

  import stainless.lang.Map // Required to have support for Maps

  val  m = Map[Int, Boolean](42 -> false)

  m(index)
  m isDefinedAt index
  m contains index
  m.updated(index, value)
  m + (index -> value)
  m + (value, index)
  m.get(index)
  m.getOrElse(index, value2)


Function
********

.. code-block:: scala

  val f1 = (x: Int) => x + 1                 // simple anonymous function

  val y  = 2
  val f2 = (x: Int) => f1(x) + y             // closes over `f1` and `y`
  val f3 = (x: Int) => if (x < 0) f1 else f2 // anonymous function returning another function

  list.map(f1)      // functions can be passed around ...
  list.map(f3(1) _) // ... and partially applied

.. note::
  No operators are defined on function-typed expressions, so specification is
  currently quite limited.



Unsigned integers
*****************

``stainless.math.Unsigned`` provides the unsigned integer types ``UByte``, ``UShort``, ``UInt`` and
``ULong``, of 8, 16, 32 and 64 bits. They are supported for verification, by GenC (where they become
``uint8_t``, ..., ``uint64_t``) and on the JVM, with the same semantics.

These examples are taken from `Unsigned2.scala
<https://github.com/epfl-lara/stainless/blob/master/frontends/benchmarks/verification/valid/MicroTests/Unsigned2.scala>`_.

.. code-block:: scala

  import stainless.math.Unsigned._

  // Unsigned values are written with conversions from `Int`, `Long` or `BigInt` literals
  val x1: UByte = 145.toUByte
  val big: ULong = BigInt("18446744073709551615").toULong
  assert(big == ULong.MaxValue)

  val x2: Byte = x1.toByte // reinterpretation of the bits of an unsigned value as a signed value
  assert(x2 == (-111: Byte))

  // and conversely
  assert(x2.toUByte == x1)

  // Unsigned values can be converted to larger unsigned types (zero-extension)
  val x4: UShort = x1.toUShort
  assert(x4 == 145.toUShort)

  // or to smaller unsigned types (truncation).
  val x5: UByte = 401.toUShort.toUByte
  assert(x5 == 145.toUByte) // 401 % 2^8 == 145

  // Conversions to larger signed types preserve the value
  assert(x1.toInt == 145)

  // Signed values are sign-extended before being reinterpreted as unsigned values
  assert(x2.toUShort == 65425.toUShort) // 2^16 - 111

  // Constants for the minimum and maximum values
  assert(UByte.MaxValue == 255.toUByte)
  assert(UByte.MinValue == 0.toUByte)

Arithmetic operations (``+``, ``-``, ``*``, unary ``-``) and ``<<`` wrap around, comparisons, ``/``
and ``%`` are unsigned, and ``>>>`` is a logical shift (there is no ``>>``). The shift amount is read as an
unsigned value, and shifting by the size of the type or more yields ``0``. ``toBigInt`` returns the
represented (non-negative) integer, which is convenient in specifications. Arrays are indexed with
``Int``\ s: use ``a(i.toInt)`` for an unsigned index ``i``.

On the JVM, the unsigned types are opaque type aliases of the signed types of the same size, which
hold the same bits. The Scala compiler therefore rejects comparing an unsigned value with ``==`` to a
number of another type: write ``x == 200.toUByte`` rather than ``x == 200``. For the same reason,
``toString`` (and string interpolation) shows the signed value: use ``toStringUnsigned`` instead.
Stainless treats ``toStringUnsigned`` as an uninterpreted function (it is ``@extern``): it can be used in
verified code, but nothing is known about its result, except that it only depends on its argument.

There are no implicit conversions to the unsigned types: literals are written with the conversions
from the signed types and from ``BigInt`` (``200.toUByte``, ``4000000000L.toUInt``,
``BigInt("18446744073709551615").toULong``), which Stainless extracts as literals when they are in the
range of the type. Out of range, these conversions truncate their argument (``300.toUByte`` is ``44``).
