.. _genc:

Generating C Code
=================

Stainless can generate from Scala code an equivalent and safe C99 code. Using the verification, repair and
synthesis features of Stainless this conversion can be made safely. Additionally, the produced code can be
compiled with any standard-compliant C99 compiler to target the desired hardware architecture
without extra dependencies. The initial description of GenC, which has evolved since then, can be found in `Extending Safe C Support In Leon
<https://infoscience.epfl.ch/record/227942/files/Extending%20Safe%20C%20Support%20In%20Leon.pdf>`_.
Furthermore, this Master Thesis Report explains how to achieve compliance under the `MISRA C
<https://en.wikipedia.org/wiki/MISRA_C>`_ guidelines.

To convert a Scala program, please use the ``--genc`` option of Stainless.

The option ``--genc-output=file`` specifies the file name for GenC output (default: ``stainless.c``).


.. NOTE::
  Currently the memory model is limited to stack allocation and global state. Hence, no dynamic allocation
  is done using ``malloc`` function family.


Requirements
------------

The following is required from the Scala program fed to GenC:

 - Functions compiled to C, and the types they use,
   should be exclusively in the set of features described below, with the
   exceptions of the (ghost) code used for verification conditions;

 - The program should be successfully verified with the ``--strict-arithmetic`` (enabled by default)
   flag to ensure that arithmetic operations, array accesses, function
   preconditions and so on, are safely converted into C code.


The generated C code should be compiled with a C99-compliant compiler that
satisfies these extra conditions:

 - ``CHAR_BITS`` is defined to be 8;

 - The ``int8_t``, ``int16_t``, ``int32_t``, ``int64_t`` and ``uint8_t``, ``uint16_t``, ``uint32_t``, ``uint64_t`` types are available (see :doc:`Verifiable Scala <verifiablescala>` for description);

 - Casting from unsigned to signed integer, and vice-versa, is not well supported at the moment.


Export
------

Functions and classes can be marked with ``@cCode.export`` (``import stainless.annotation._``), 
which affects GenC compilation in several ways.
First, the names of these functions and classes will not get mangled when generating the C code.
Second, the signatures of the functions, and the type definitions corresponding to exported classes,
will go into the header file (by default ``stainless.h``).
Finally, preconditions of exported functions (which are meant to be called from external C code),
are transformed into runtime assertions.

Names
-----

The generated C code keeps the names of the Scala program. A function, a class, a constant or a
global variable has its Scala name in C when no other definition of the generated code has that
name. When several of them have the same name, each one is also named after the objects, the
classes and the packages that enclose it, from the innermost, as far as it takes to tell them
apart. A function that is defined in another function is named after that function.

.. code-block:: scala

  object Rect {
    def area(w: Int, h: Int): Int = w * h    // Rect_area
    def isSquare(w: Int, h: Int): Boolean = w == h  // isSquare
  }

  object Square {
    def area(s: Int): Int = s * s            // Square_area
  }

The names that C reserves are avoided in the same way: the keywords, and the names that the
standard headers included by the generated code declare. A function ``remove`` of an object
``Table`` becomes ``Table_remove`` in a program that prints, since the generated code then
includes ``stdio.h``.

A few more rules complete the names:

- The name of an instantiation of a generic definition ends with the names of its types, as in
  ``swap_int32`` or ``Box_Rect``.
- The definitions that are exported (``@cCode.export``), annotated with ``@cCode.noMangling``
  or defined outside of the generated code (``@cCode.drop``, ``@cCode.globalExternal``) always
  have their Scala names. GenC rejects a program in which two of those that it defines have
  the same name, or in which one has a name that C reserves.
- A number is added to the names that these rules do not tell apart, such as those of two
  overloads of an object: ``area`` and ``area_1``.
- A local variable or a parameter has its Scala name, followed by a number when a definition of
  the generated code or another variable of its function has that name, or when C reserves it.
  The same holds for a field whose name C reserves.

GenC also adds definitions of its own to the program: temporary variables, the constant
``tag_Circle`` that tells a class ``Circle`` apart from the other classes of its hierarchy, the
function ``equals_Point`` that compares two objects of a class ``Point``, or the type
``array_int32`` of the arrays of ``Int``. Their names differ from the names of the Scala program:
when the program has a definition or a variable named ``tag_Circle``, the constant is
``tag_Circle_0``.

Supported Features
------------------

The supported subset of Scala includes part of the core languages features, as well as some
imperative features, while ensuring the same expression execution order in both
languages.


Types
*****

The following raw types and their corresponding literals are supported:

.. list-table::
  :header-rows: 1

  * - Scala
    - C99
  * - ``Unit``
    - ``void``
  * - ``Boolean``
    - ``bool``
  * - ``Byte`` (8-bit integer)
    - ``int8_t``
  * - ``Short`` (16-bit integer)
    - ``int16_t``
  * - ``Int`` (32-bit integer)
    - ``int32_t``
  * - ``Long`` (64-bit integer)
    - ``int64_t``
  * - ``UByte`` (8-bit unsigned integer)
    - ``uint8_t``
  * - ``UShort`` (16-bit unsigned integer)
    - ``uint16_t``
  * - ``UInt`` (32-bit unsigned integer)
    - ``uint32_t``
  * - ``ULong`` (64-bit unsigned integer)
    - ``uint64_t``

Additionally, GenC has partial support for character and string literals made
of ASCII characters only but it has no API to manipulate strings at the moment:
``Char`` is mapped to ``char`` and ``String`` is mapped to ``char*``.

Tuples
^^^^^^

Using ``TupleN[T1, ..., TN]`` results in the creation of a C structure with the
same fields and matching types for every combination of any supported type
``T1, ..., TN``. The name of the generated structure will be unique and reflect
the sequence of types.


Arrays
^^^^^^

GenC represents an array by a pointer to an array of unknown bound and its length.
For ``Array[Int]`` the generated C type is

.. code-block:: C

  typedef struct {
    int32_t (*data)[];
    int32_t length;
  } array_int32;

C callers take the address of the whole array and dereference it before indexing.
Passing the struct by value shares the elements with the caller.

.. code-block:: C

  int32_t buffer[3] = { 1, 2, 3 };
  array_int32 a = { .data = &buffer, .length = 3 };
  (*a.data)[1] = 42;  // updates buffer[1]

When migrating C code, change ``.data = buffer`` to ``.data = &buffer`` for an array
declared as ``int32_t buffer[N]``, and ``a.data[i]`` to ``(*a.data)[i]``. Taking the
address of an ``int32_t *`` variable would give an ``int32_t **``, which has the wrong type.
For a dynamically allocated buffer, C callers can assign the result of
``calloc(n, sizeof(int32_t))`` directly to ``a.data`` and check it for ``NULL`` before use.

C forbids zero-length arrays. GenC uses ``NULL`` for an empty array literal. A
variable-length array with a run-time length of zero has one unused element.

.. NOTE::

  GenC allocates local arrays on the stack, so functions cannot return them. This limitation is
  extended to other types having an array as field. In some cases, it is acceptable to use the
  ``@cCode.inline`` annotation from Stainless's library to workaround this limitation.

For case classes containing arrays whose length is known at compile time, we avoid
using a ``struct`` wrapper for the array, and instead directly inline the array
in the ``struct`` of the case class. We trigger this optimized transformation
when the array length is specified in the case class invariant (with ``require``)
as a conjunct. The left-hand-side needs to be ``a.length`` where ``a`` is the
array, and the right-hand-side needs to be a positive constant (or evaluate to a
positive constant at compile time).

See below for a case class with a fixed length array and its transformation in C:

.. code-block:: scala

  val CONSTANT1: UShort = 5.toUShort
  val CONSTANT2: UShort = 12.toUShort
  val CONSTANT3: UShort = CONSTANT1 + CONSTANT2

  @cCode.export
  case class W(x: Int, a: Array[Int], y: Int) {
    require(
      a.length == CONSTANT3.toInt &&
      0 <= x && x <= 1000 &&
      0 <= y && y <= 1000
    )
  }

.. code-block:: C

  typedef struct {
    int32_t x;
    int32_t a[17];
    int32_t y;
  } W;

.. NOTE::

  As such an array is part of the ``struct`` of its case class, it cannot refer to another
  array: the constructor of the case class must be given an array literal or a call to
  ``Array.fill`` for it. The array always gets the length specified in the invariant, so the
  size given to ``Array.fill`` is not evaluated, and must not have side effects.

Classes
^^^^^^^

The support for classes is restricted to non-recursive ones so that instances
of such data-types live on the stack. The following language features are available:

  - ``case class`` with mutable ``var`` fields;

  - generics:

    + similarly to ``Array[T]`` or tuples, each combination of type parameters
      is mapped to a specific C structure;

  - inheritance:

    + when all leaf classes have no fields, the class hierarchy is mapped to a
      C enumeration,

    + otherwise, a tagged-union is used to represent the class hierarchy in C;

  - external types:

    + see ``@cCode.typedef`` below.


Functions
*********

Functions with access to the variables in their respective scopes.  The
following language features are available:

  - top level, nested or member functions:

    + both ``val`` and ``var`` are supported for local variable with the limitations imposed by
      the imperative phases of Stainless

  - generics:

    + each combination of type parameters generates a different, specialised C function;

  - overloading:

    + the Scala compiler is responsible for identifying the correct function at each call site;

  - higher-order functions:

    + named functions that do not capture their environment can be used as value;

  - external functions:

    + see ``@cCode.function`` below;

Since strings of characters are currently not (fully) available, in order to generate an executable
program, one has to define a main function without any argument, whose return type can be ``Int``
or ``Unit``:

.. code-block:: scala

    @cCode.export
    def main(): Unit = {
      // main code goes here
    }


Constructs
**********

The idiomatic ``if`` statements such as ``val b = if (x >= 0) true else false`` are converted into
a sequence of equivalent statements.

Imperative ``while`` loops are also supported.

*Pattern matching* is supported, with the exception of the *Unapply
Patterns*, as long as it is exempt of side effect. As verification checks that
matches are exhaustive, the C code does not test the pattern and the guard of
the last case of a match.

Assertions, invariant, pre- and post-conditions are not translated into C99 and are simply ignored.


Operators
*********

The following operators are supported:

.. list-table::
  :header-rows: 1

  * - Category
    - Operators
  * - Boolean operators
    - ``&&``, ``||``, ``!``, ``!=``, ``==``
  * - Comparision operators over integers
    - ``<``, ``<=``, ``==``, ``!=``, ``>=``, ``>``
  * - Comparision operators over instances of classes
    - ``==``, ``!=``
  * - Arithmetic operators over integers
    - ``+``, ``-`` (unary & binary), ``*``, ``/``, ``%``
  * - Bitwise operators over integers
    - ``&``, ``|``, ``^``, ``~``, ``<<``, ``>>>``


Global State
------------

At the moment, Stainless does not support global mutable variables declared in objects.
It is however possible to simulate global state by using classes marked with ``@cCode.global``,
as shown in the `Global.scala
<https://github.com/epfl-lara/stainless/blob/master/frontends/benchmarks/genc/valid/Global.scala>`_
example:

.. code-block:: scala

  @cCode.global
  case class GlobalState(
    val data: Array[Int] = Array.fill(100)(0),
    var stable: Boolean = true,
    var x: Int = 5,
    var y: Int = 7,
  ) {
    require(
      data.length == 100 && (
        !stable || (
          0 <= x && x <= 100 &&
          0 <= y && y <= 100 &&
          x + y == 12
        )
      )
    )
  }

.. note::

  In classes annotated with ``@cCode.global``, only arrays with a fixed length are
  allowed. Please check the paragraph about arrays to learn how to specify the array length.

This annotation triggers some checks to make sure that indeed the ``GlobalState`` class
(the name of the class can be changed, and there can be multiple such classes) is used as a global
state:

* Functions can take as argument at most one instance per each global class such as ``GlobalState``.
* There can be at most one instance created for each global class such as ``GlobalState``
  (in a function that doesn't already take an instance of that class as argument).
* A ``GlobalState`` instance can only be used for reads and assignments (e.g. it cannot be let bound, except for the declaration mentioned above).
* The only global state that can be passed to other functions is the one we create or the one we received as a function argument.

These checks ensure that the fields of ``GlobalState`` can be compiled as global variables in ``C``.
Consider the ``move`` function from the `Global.scala
<https://github.com/epfl-lara/stainless/blob/master/frontends/benchmarks/genc/valid/Global.scala>`_
example:

.. code-block:: scala

  def move()(implicit state: GlobalState): Unit = {
    require(state.stable && state.y > 0)
    state.stable = false
    state.x += 1
    state.y -= 1
    state.data(state.y) = 1
    state.stable = true
    if (state.y > 0) move()
 }.ensuring(_ => state.stable)

After compilation to C, we get the following function, with global declarations
``stable``, ``x``, ``y``, and ``data``.

.. code-block:: C

  int32_t data[100] = { 0 };
  bool stable = true;
  int32_t x = 5;
  int32_t y = 7;

  void move() {
      stable = false;
      x = x + 1;
      y = y - 1;
      data[y] = 1;
      stable = true;
      if (y > 0) {
          move();
      }
  }

Note that the initial values for the global variables correspond to the default values given
in the Stainless class declaration (default values are mandatory when using the ``@cCode.global``
annotation). When creating a global state instance (the only one), we do not pass arguments, to
make sure that the instance is created using the default values:

.. code-block:: scala

  @cCode.export
  def main() {
    implicit val gs = GlobalState()
    StdOut.print(gs.x)
    StdOut.print(gs.y)
    move()
    StdOut.print(gs.data(6))
    StdOut.print(gs.data(7))
    StdOut.print(gs.x)
    StdOut.println(gs.y)
  }

Stainless supports two variants of the ``@cCode.global`` annotation, namely ``@cCode.globalUninitialized``
and ``@cCode.globalExternal``. The first one generates global declarations without initial
values. These global variables are thus initialized according to C semantics, and there can be
a mismatch between the global state instance created by the user, and the initial values in C.
The second one hides the global declarations, which can be useful when interacting with C code
that declares global variables outside of the Stainless program.


Constants
---------

Top-level ``val``\ s (i.e., ``val``\ s defined in objects) are immutable, so GenC translates them
to ``static const`` global variables:

.. code-block:: scala

  object Limits {
    val MaxF: Int = 65535
    val ErrMalformed: Int = -2
  }

  @cCode.export
  def check(f: Int): Int = {
    if (0 < f && f <= Limits.MaxF) f else Limits.ErrMalformed
  }

.. code-block:: C

  static const int32_t MaxF = 65535;
  static const int32_t ErrMalformed = -2;

  STAINLESS_FUNC_PURE int32_t check(int32_t f) {
      if (0 < f && f <= MaxF) {
          return f;
      } else {
          return ErrMalformed;
      }
  }

Constants of case class types are supported as well; they are initialised with (designated)
initialiser lists. In C, the initial value of a global variable must be a constant expression,
which a ``const`` variable is not: GenC therefore inlines the values of the constants that
appear in the initial value of another constant (e.g., ``val MaxPlusOne = Limits.MaxF + 1``
becomes ``static const int32_t MaxPlusOne = 65535 + 1;``), and rejects initial values that are
not constant expressions, such as function calls. An initial value may also refer to a value
annotated with ``@cCode.drop``, which must then be defined as a constant expression (e.g., as a
macro) on the C side.

Constants are only translated if they are used by the translated code, unless they are annotated
with ``@cCode.export``, in which case they are defined in the generated header file so that they
can be used from C code:

.. code-block:: scala

  @cCode.export
  val ErrMalformed: Int = -2

.. code-block:: C

  static const int32_t ErrMalformed = -2;

Function values that GenC supports (lambdas that directly call a named function) can be used as
constants as well; they become constant function pointers. An exported function constant must
refer to an exported function, as the former is defined in the header file.

Constants annotated with ``@cCode.define`` are translated to preprocessor macros instead
(``#define MaxF 65535``). Such macros are integer constant expressions in C99, and can therefore
be used in ``case`` labels or as array sizes at file scope, but they are untyped. Like other
constants, they are placed in the header file when they are also exported.

Finally, ``val`` fields of ``@cCode.global`` classes are declared ``const`` as well when their
type is immutable (e.g., ``val limit: Int = 10``), while ``var`` fields and fields of mutable
types (e.g., arrays) remain regular global variables.


Custom Conversion
-----------------

When it comes to function using system calls, such as I/Os, no automated conversion is possible. In
those situations the user can define his own implementation for functions, add manual conversion
from Scala types to C types or even drop some functions and types from the translation, with
``@cCode.function``, ``@cCode.typedef`` and ``@cCode.drop`` annotations from the package
``stainless.annotation``. Their usage is described below.


Custom Function Implementation
******************************

In order to circumvent some current limitations of GenC, one can use ``@cCode.function(code,
includes)`` to define the corresponding implementation of any top-level function or method, usually
accompanied by ``@extern``. GenC never compiles the Scala body of such a function: when the function
is ``@extern``, its body is ignored altogether, and can use any feature of Scala. To have GenC
compile the body of an ``@extern`` function instead, annotate it with ``@gencVisible``
(see :ref:`genc-visible`). Its usage is as follows:

  * For convenience, the C implementation generated by ``code`` is represented using a String and
    not an Abstract Syntax Tree. The user is responsible for the correctness of the provided C99
    code.  Because GenC might rename the function, e.g. to deal with overloading, the special
    ``__FUNCTION__`` token should be used instead of the original name. Furthermore, the parameters
    and return type should match the signature automatically generated by GenC.

  * GenC also declares the function, with the part of ``code`` that precedes the body of the function.
    Hence ``code`` should be the definition of this function only.

  * The optional parameter ``includes`` can hold a colon separated list of required C99 include
    header files.

Here is a typical example:

.. code-block:: scala

    // Print a 32-bit integer using the *correct*
    // format for printf in C99
    @cCode.function(
      code = """
        | void __FUNCTION__(int32_t x) {
        |  printf("%"PRIi32, x);
        | }
        """,
      includes = "inttypes.h:stdio.h"
    )
    def myprint(x: Int): Unit = {
      print(x)
    }


.. _genc-visible:

Definitions Only Visible to GenC
********************************

The ``@gencVisible`` annotation, of the package ``stainless.annotation``, keeps for GenC a
definition that verification ignores (``@ignore``) or trusts (``@extern``). A data structure can
thus be specified with ghost values, on which the proofs are done, and implemented with values that
only GenC sees.

.. list-table::
   :header-rows: 1
   :widths: 34 33 33

   * - Definition
     - Verification
     - GenC
   * - ``@extern @gencVisible`` function
     - only uses its contract
     - compiles its body
   * - ``@ignore @gencVisible`` function
     - does not see it
     - compiles it
   * - ``@ignore @gencVisible`` constructor field
     - does not see it
     - compiles it as a field
   * - ``@ignore @gencVisible val`` in the body of a class
     - does not see it
     - compiles it as a function
   * - ``@ghost`` definition
     - sees it
     - drops it

Without ``@gencVisible``, nothing changes: Stainless skips the ``@ignore`` definitions and the
bodies of the ``@extern`` functions, with or without GenC, and GenC requires a ``@cCode.function``
implementation for the ``@extern`` functions that it uses.

Stainless reads the ``@gencVisible`` definitions as any other definition, whether GenC runs or not:
the program that is verified does not depend on ``--genc``. The definitions are then removed for
verification, and kept for GenC.

**Functions.** GenC compiles the body of an ``@extern @gencVisible`` function, instead of requiring
a ``@cCode.function`` implementation, and compiles ``@ignore @gencVisible`` functions. These
functions are thus part of the program: they have to fit in the subset of Scala that Stainless
supports, as any other function, and Stainless rejects them otherwise, with or without GenC.
Verification does not check the body of an ``@extern`` function against its contract: the contract
is an axiom, and it is up to the user to make sure that the body satisfies it.

To use other features of Scala in the body of a function, do not annotate it with
``@gencVisible``: implement it in C with ``@cCode.function``, or drop it with ``@cCode.drop``.

.. code-block:: scala

    // Rejected: the body, which GenC compiles, uses a class that Stainless does not support
    @extern @gencVisible
    def now(): Long = java.lang.System.nanoTime()

    // Accepted: the body is ignored, and GenC uses the C code
    @extern
    @cCode.function(code = "int64_t __FUNCTION__(void) { return clock(); }", includes = "time.h")
    def now(): Long = java.lang.System.nanoTime()

``@gencVisible`` only annotates ``@ignore`` or ``@extern`` functions, and ``@ignore`` fields:
Stainless rejects it elsewhere.

**Fields.** An ``@ignore @gencVisible`` constructor field, which may be a ``var``, is a field of the generated
structure. Verification removes it, along with its argument in every construction of the class:

.. code-block:: scala

    // Verification sees Counter(count: BigInt), and GenC a structure holding `ticks`
    final case class Counter(@ignore @gencVisible private var ticks: Int, @ghost private var count: BigInt)

    val c = Counter(0, BigInt(0)) // for verification, Counter(BigInt(0))

An ``@ignore @gencVisible val`` of the body of a class is compiled into a function, which evaluates its
initialiser at each access, as the other fields that are not constructor parameters. Its initialiser
has to be supported.

**Where they can be used.** The ``@ignore @gencVisible`` definitions do not exist for verification.
They can only be used in what verification does not see either: other ``@ignore @gencVisible``
definitions, and the bodies of ``@extern @gencVisible`` functions. Stainless rejects any other use,
for example:

.. code-block:: text

    Cannot access @ignore @gencVisible field `ticks` outside of @extern @gencVisible and
    @ignore @gencVisible functions.

A typical ``@extern @gencVisible`` function reads or updates these fields, and has a contract that
states what it does on the ghost fields.

**Limitations.**

  * ``@gencVisible`` does not annotate classes and objects: ``@ignore`` ones are not compiled.

  * A ``var`` cannot be declared in the body of a concrete class: it has to be a constructor
    parameter. Stainless rejects an ``@ignore @gencVisible var`` of the body of a class:

    .. code-block:: text

        GenC cannot compile the @gencVisible variable ticks, as it is declared in the body of
        Counter. Make ticks a constructor parameter: `@ignore @gencVisible var ticks` is then a
        field for GenC, which verification does not see.

  * A class with an ``@ignore @gencVisible`` constructor field has no ``copy`` method for Stainless.

For example, verification sees a ``Counter`` holding a ghost ``BigInt``, while GenC compiles it into
a 32-bit integer (see `GencVisibleDefinitions.scala
<https://github.com/epfl-lara/stainless/blob/main/frontends/benchmarks/genc/valid/GencVisibleDefinitions.scala>`_):

.. code-block:: scala

    final case class Counter(@ignore @gencVisible private var ticks: Int, @ghost private var count: BigInt) {
      require(0 <= count && count <= 1000)

      // Only GenC sees this field, which it compiles into a function
      @ignore @gencVisible val limit: Int = 1000

      @extern @gencVisible @pure
      def read: Int = {
        ticks
      }.ensuring(res => BigInt(res) == count)

      @extern @gencVisible
      def tick(): Unit = {
        require(count < 1000)
        ticks = if (ticks < limit) increment(ticks) else ticks
        ghost { count = count + 1 }
      }.ensuring(_ => count == old(this).count + 1)
    }

    // Only used in the bodies that GenC compiles
    @ignore @gencVisible
    def increment(x: Int): Int = x + 1

    // Verified with the contract of `tick` only
    def tickTwice(c: Counter): Unit = {
      require(c.read <= 998)
      c.tick()
      c.tick()
    }

GenC generates the following C code for it (without the purity attributes), where the structure
with a single field is the field itself:

.. code-block:: c

    static int32_t increment(int32_t x) {
        return x + 1;
    }

    static int32_t limit(int32_t* thiss) {
        return 1000;
    }

    static int32_t read(int32_t* thiss) {
        return *thiss;
    }

    static void tick(int32_t* thiss) {
        int32_t norm_0;
        if ((*thiss) < limit(thiss)) {
            norm_0 = increment(*thiss);
        } else {
            norm_0 = *thiss;
        }
        *thiss = norm_0;
    }

The ``LArray`` of the library is implemented this way: verification only sees the ``List`` of its
elements, and GenC compiles its array. An ``LArray[Int]`` is an array of ``int32_t`` in C.


Custom Type Translation
***********************

When a whole type need to be represented using a special C type, the ``@cCode.typedef(alias,
include)`` annotation can be used. Here the ``include`` parameter is also optional, however it can
only refer to one header, as it is not expected to have a type defined in several headers. The
``alias`` string must represent an existing and valid type.

Using an aliasing from ``S`` to ``C`` implies that every function that accept a ``S`` in the input
program must accept a ``C`` in the generated C code. Usually, using this annotation implicates
manually defining the implementation of functions using this type with ``@cCode.function``.

Here is an example:

.. code-block:: scala

    @cCode.typedef(alias = "FILE*", include = "stdio.h")
    case class MyFile( ...


Ignore Function or Type
***********************

It is also possible to skip the translation of some functions or types that are only used as
implementation details in proofs, for example, using the ``@cCode.drop()`` annotation.


API For Safe Low Level Programs
-------------------------------

In this section we describe the APIs that can be used to make the bridge between some Scala
programming facilities and their low level, equivalent, C features.


I/Os
****

Similarly to Scala's ``scala.io.StdIn`` and ``scala.io.StdOut``, Stainless provides ``stainless.io.StdIn`` and
``stainless.io.StdOut``. These two APIs are provided with equivalent C code for easy translation with
GenC, but are also shaped to allow users to write proofs in a non-deterministic environment.


Furthermore, Stainless provides ``stainless.io.FileInputStream`` to read data and
``stainless.io.FileOutputStream`` to write data to a file with a C99 compatible API.

.. NOTE::

    It is important that you close the stream after it was created or your C
    application might leak resources.
