.. _ghosttraits:

Ghost Traits
============

A ghost trait states properties that the classes extending it must
satisfy, without changing how these classes are verified. It is a trait
annotated with ``@ghost``. It only has methods, which are all ghost:
Stainless copies these methods into each class that extends the trait,
and then removes the trait from the program.

Why ghost traits
----------------

Extending a trait usually makes a class harder to verify:

- the class is no longer a plain algebraic data type, so its values are
  encoded with their runtime type;
- the calls to its methods are dispatched over the subclasses of the
  trait, including the ones that are not known yet when the trait is not
  sealed.

This is the price for using the trait as a type. A trait that is only
there to ask for proofs does not need it: it has no values of its own, and
its methods only speak about their parameters. Marking it ``@ghost``
tells Stainless so. The class is then verified as if it did not extend
the trait, with the methods of the trait added to it.

Defining a ghost trait
----------------------

.. code-block:: scala

  import stainless.lang._
  import stainless.annotation._

  @ghost
  trait Bounded[A] {
    // A lemma: the type of its result is what it states
    def lemmaBounded(a: A, f: A => BigInt): {u: Unit with max(a, f) >= f(a)} = ()

    // A method that the class has to implement, within this contract
    def bound(a: A, f: A => BigInt): BigInt = {
      require(f(a) >= 0)
      AbstractMethodBody[BigInt]()
    }.ensuring(res => res >= f(a))

    // The methods of the trait can call each other
    def lemmaBoundPositive(a: A, f: A => BigInt): Unit = {
      require(f(a) >= 0)
      assert(bound(a, f) >= 0)
    }
  }

  def max[A](a: A, f: A => BigInt): BigInt = if (f(a) >= 0) f(a) else BigInt(0) - f(a)

The methods of a ghost trait are ghost, with or without their own
``@ghost`` annotation. They are of three kinds:

- **A lemma with a default proof.** The property is the
  :doc:`refinement <refinementtypes>` of the result type, or an
  ``ensuring``, and the body is the proof. With the body ``()``, the solver
  has to prove the property alone.
- **A method without a body**, written with ``AbstractMethodBody``. Its
  ``require`` and ``ensuring`` are its contract, and each class has to
  implement it.
- **Any other ghost method**, with a body that is shared by the classes.

Extending a ghost trait
-----------------------

Any class can extend a ghost trait, also a class that is used in the code
that is executed. It extends the trait at the types that the methods are about, most
often its own type:

.. code-block:: scala

  case class Point(x: BigInt, y: BigInt) extends Bounded[Point] {
    @ghost
    override def bound(a: Point, f: Point => BigInt): BigInt = {
      require(f(a) >= 0)
      f(a) + 1
    }.ensuring(res => res > f(a))
  }

  class Interval(val lo: BigInt, val hi: BigInt) extends Bounded[BigInt] {
    // An override is the proof of the lemma
    @ghost
    override def lemmaBounded(a: BigInt, f: BigInt => BigInt): {u: Unit with max(a, f) >= f(a)} = {
      assert(max(a, f) >= f(a))
    }

    // An override may ask for less than the trait
    @ghost
    override def bound(a: BigInt, f: BigInt => BigInt): BigInt = max(a, f)
  }

For each method of the trait:

- **If the class does not override it**, the class gets the method of the
  trait, with the type arguments of the ``extends`` clause in place of the
  type parameters of the trait. Its body is verified for the class:
  ``Point`` has to satisfy ``lemmaBounded`` without help.
- **If the class overrides it**, the override is annotated with ``@ghost``
  (the class is not ghost, so its methods are not ghost by default). It is
  verified as written, and Stainless also checks that it respects the
  contract of the trait: under the precondition of the trait, the override
  can be called, and its result has the type and the postcondition that
  the trait asks for. An override can thus have a weaker precondition and
  a stronger postcondition, as for any override. This is how a class gives
  the proof of a lemma that the solver does not find alone.
- **If the method has no body**, the class has to override it.

``Point`` is still a case class like any other: it is an algebraic data
type, and its values are compared structurally.

Using the methods
-----------------

The methods of the trait are methods of the class. They are called on its
values, in ghost code, and a lemma is used by calling it:

.. code-block:: scala

  @ghost
  def example(p: Point, f: Point => BigInt): Unit = {
    require(f(p) >= 0)
    p.lemmaBounded(p, f)
    assert(max(p, f) >= f(p))
    assert(p.bound(p, f) > f(p))   // the postcondition of the override
  }

A call uses the contract of the method of the class, as the receiver is
always a value of a class: there is no dispatch.

What Stainless does
-------------------

The phase ``GhostTraits`` rewrites the classes above into:

.. code-block:: scala

  case class Point(x: BigInt, y: BigInt) {
    // Not overridden: the method of the trait, for Point
    @ghost
    final def lemmaBounded(a: Point, f: Point => BigInt): {u: Unit with max(a, f) >= f(a)} = ()

    @ghost
    final def lemmaBoundPositive(a: Point, f: Point => BigInt): Unit = {
      require(f(a) >= 0)
      assert(this.bound(a, f) >= 0)
    }

    // Overridden: the override, as written
    @ghost
    def bound(a: Point, f: Point => BigInt): BigInt = {
      require(f(a) >= 0)
      f(a) + 1
    }.ensuring(res => res > f(a))

    // The check of the override: the contract of the trait around a call to it
    @ghost
    final def boundOverride(a: Point, f: Point => BigInt): BigInt = {
      require(f(a) >= 0)
      this.bound(a, f)
    }.ensuring(res => res >= f(a))
  }

The verification conditions of a method that is not overridden are
reported under its name, at the position of the trait (or of the class,
when the trait is in the Stainless library). The ones of the
check of an override are reported under the name of the method followed
by ``Override``: ``boundOverride`` above.

These methods are always verified for the classes of the program, also
when ``--functions`` selects other functions.

Restrictions
------------

A ghost trait:

- only has methods: no fields and no type members;
- does not extend another class or trait;
- can only be extended. It cannot be the type of a value or of a
  parameter, a bound of a type parameter, or tested with ``isInstanceOf``.

As the trait is not a type, a function cannot abstract over the classes
that extend it: there is no ``def f[A <: Bounded[A]](a: A)``. Use an
ordinary trait, or a :doc:`type class with laws <laws>`, when generic
code has to rely on the methods.

In a class that extends a ghost trait:

- the overrides are annotated with ``@ghost``;
- a method of the trait cannot be called on ``super``.

Two remarks on the refinements of result types:

- the bound variable has to be named: ``{u: Unit with p}``, as Scala does
  not accept ``{_: Unit with p}``;
- the type of an override has to be the one of the trait, with the types
  of the class: the Scala compiler rejects another refinement.

Ghost traits, ghost classes and laws
------------------------------------

- Only a trait can be annotated with ``@ghost``: there are no ghost
  classes. To keep data that only the proofs use, give a class
  :doc:`ghost fields <ghost>`, or use an ordinary class in ghost code only
  (in ghost variables, ghost parameters and ghost methods).
- A trait with :doc:`laws <laws>` is an ordinary trait, used as a type
  class: functions take its instances as parameters, and its laws are
  checked in its subclasses. A ghost trait costs the class nothing, but
  cannot be abstracted over.

In the library
--------------

``stainless.lang.EqualsLaws`` is a ghost trait. A class that overrides
``equals`` has to extend it, which makes Stainless check that this
``equals`` is an equivalence relation (see :doc:`verifiablescala`):

.. code-block:: scala

  @ghost
  trait EqualsLaws[A] {
    @ghost
    def lawEqualsReflexive(a: A): {u: Unit with a == a} = ()

    @ghost
    def lawEqualsSymmetric(a1: A, a2: A): {u: Unit with (a1 == a2) ==> (a2 == a1)} = ()

    @ghost
    def lawEqualsTransitive(a1: A, a2: A, a3: A): {u: Unit with (a1 == a2 && a2 == a3) ==> (a1 == a3)} = ()
  }

The methods of the trait are copied into the class before ``==`` is
resolved, so the ``==`` on ``A`` above is the ``equals`` of the class.
