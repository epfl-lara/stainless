/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction

import org.scalatest.funsuite.AnyFunSuite

import scala.collection.mutable.ListBuffer

import xlang.{trees => xt}

/** Checks that the `@gencVisible` definitions, which only GenC compiles, do not reach verification: the
  * [[xlang.GencVisibleDefinitions]] phase, first of the verification pipeline, removes all of them.
  */
class GencVisibleDefinitionsSuite extends AnyFunSuite with InputUtils {

  val sources = List(
    """import stainless.lang.{ghost => ghostExpr, *}
      |import stainless.annotation.*
      |import stainless.collection.*
      |import stainless.lang.StaticChecks.*
      |
      |object GencVisibleDefs {
      |  final case class Counter(@ignore @gencVisible var ticks: Int, @ghost var count: BigInt, id: Int) {
      |    @ignore @gencVisible val limit: Int = 1000
      |
      |    @ghost
      |    def value: BigInt = count
      |
      |    @extern @gencVisible @pure
      |    def read: Int = {
      |      ticks
      |    }.ensuring(res => BigInt(res) == value)
      |
      |    @extern @gencVisible
      |    def tick(): Unit = {
      |      ticks = if (ticks < limit) increment(ticks) else ticks
      |      ghostExpr { count = count + 1 }
      |    }.ensuring(_ => value == old(this).value + 1)
      |  }
      |
      |  @ignore @gencVisible
      |  def increment(x: Int): Int = x + 1
      |
      |  @extern @gencVisible
      |  def twice(x: Int): Int = {
      |    increment(x) + x - 1
      |  }.ensuring(res => res == 2 * x)
      |
      |  // Not @gencVisible: the frontend drops its body
      |  @extern
      |  def plain(x: Int): Int = {
      |    x.toString.length
      |  }.ensuring(res => res >= 0)
      |
      |  def make(i: Int): Counter = Counter(0, BigInt(0), i)
      |
      |  def idOf(c: Counter): Int = c match {
      |    case Counter(_, _, i) => i
      |  }
      |
      |  def withLocalFunction(x: Int): Int = {
      |    @extern @gencVisible
      |    def double(y: Int): Int = {
      |      assert(y == 0) // Does not hold
      |      y + y
      |    }.ensuring(res => res == 2 * y)
      |    double(x)
      |  }
      |
      |  def withLocalClass(x: Int): Int = {
      |    case class Local(v: Int) {
      |      @extern @gencVisible
      |      def get(y: Int): Int = {
      |        assert(y == 0) // Does not hold
      |        v
      |      }
      |    }
      |    Local(x).get(x)
      |  }
      |
      |  def withLArray(n: Int): Int = {
      |    require(0 < n)
      |    val a = LArray(n, 0)
      |    a(0) = 1
      |    a(0)
      |  }
      |} """.stripMargin
  )

  val ctx: inox.Context = stainless.TestContext.empty
  import ctx.given
  val (_, xlangProgram) = load(sources)
  val symbols: xt.Symbols = xlangProgram.symbols

  /** What is `@gencVisible` in the symbols, and what uses it. */
  class Summary(syms: xt.Symbols) {
    /** The names of the definitions (functions, fields, local functions and methods) with the flag. */
    val flagged = ListBuffer.empty[String]
    /** The names of the `@extern` functions with a body, local functions and methods included. */
    val externWithBody = ListBuffer.empty[String]
    /** The functions by name, local functions and methods included. */
    val functions = ListBuffer.empty[(String, Seq[xt.Flag], xt.Expr)]
    /** The number of arguments of the constructions of `Counter`, and of sub-patterns of its patterns. */
    val counterArities = ListBuffer.empty[Int]
    /** The identifiers used in the bodies of the functions. */
    val used = ListBuffer.empty[Identifier]

    private def isGencVisible(flags: Seq[xt.Flag]): Boolean = flags.contains(xt.GencVisible)

    private def function(id: Identifier, flags: Seq[xt.Flag], fullBody: xt.Expr): Unit = {
      functions += ((id.name, flags, fullBody))
      if (isGencVisible(flags)) flagged += id.name
      if (flags.contains(xt.Extern) && xt.exprOps.BodyWithSpecs(fullBody).hasBody) externWithBody += id.name
    }

    private object traverser extends xt.ConcreteOOSelfTreeTraverser {
      override def traverse(e: xt.Expr): Unit = {
        e match {
          case xt.LetRec(fds, _) => fds.foreach(lfd => function(lfd.id, lfd.flags, lfd.fullBody))
          case xt.LetClass(classes, _) =>
            for (lcd <- classes) {
              lcd.methods.foreach(md => function(md.id, md.flags, md.fullBody))
              lcd.fields.foreach(vd => if (isGencVisible(vd.flags)) flagged += vd.id.name)
            }
          case xt.ClassConstructor(ct, args) if ct.id.name == "Counter" => counterArities += args.size
          case xt.FunctionInvocation(id, _, _) => used += id
          case xt.MethodInvocation(_, id, _, _) => used += id
          case xt.ClassSelector(_, id) => used += id
          case xt.FieldAssignment(_, id, _) => used += id
          case _ => ()
        }
        super.traverse(e)
      }

      override def traverse(pat: xt.Pattern): Unit = {
        pat match {
          case xt.ClassPattern(_, ct, subPatterns) if ct.id.name == "Counter" => counterArities += subPatterns.size
          case _ => ()
        }
        super.traverse(pat)
      }
    }

    for (fd <- syms.functions.values) {
      function(fd.id, fd.flags, fd.fullBody)
      traverser.traverse(fd.fullBody)
    }
    for (cd <- syms.classes.values) {
      if (isGencVisible(cd.flags)) flagged += cd.id.name
      cd.fields.foreach(vd => if (isGencVisible(vd.flags)) flagged += vd.id.name)
    }

    def function(name: String): (Seq[xt.Flag], xt.Expr) =
      functions.collectFirst { case (`name`, flags, body) => (flags, body) }.getOrElse(fail(s"No function $name"))

    def hasFunction(name: String): Boolean = functions.exists(_._1 == name)

    def hasBody(name: String): Boolean = xt.exprOps.BodyWithSpecs(function(name)._2).hasBody

    def fieldsOf(cls: String): Seq[String] =
      syms.classes.values.find(_.id.name == cls).getOrElse(fail(s"No class $cls")).fields.map(_.id.name)
  }

  /** The functions whose bodies only GenC compiles. */
  val gencVisibleExterns = Seq("read", "tick", "twice", "double", "get")

  test("The frontend extracts the @gencVisible definitions") {
    val before = new Summary(symbols)
    for (name <- Seq("ticks", "limit", "increment", "data") ++ gencVisibleExterns)
      assert(before.flagged.contains(name), s"$name is not @gencVisible")
    assert(before.fieldsOf("Counter") == Seq("ticks", "count", "id"))
    assert(before.fieldsOf("LArray").contains("data"))
    for (name <- gencVisibleExterns) assert(before.externWithBody.contains(name), s"$name has no body")
    assert(!before.hasBody("plain"), "the body of an @extern function without @gencVisible is extracted")
    assert(before.counterArities.nonEmpty && before.counterArities.forall(_ == 3))
  }

  test("Nothing @gencVisible remains after the phase, for verification") {
    val removedIds = symbols.functions.values.filter { fd =>
      fd.flags.contains(xt.Ignore) && fd.flags.contains(xt.GencVisible)
    }.map(_.id).toSet ++ symbols.classes.values.flatMap(_.fields).filter { vd =>
      vd.flags.contains(xt.Ignore) && vd.flags.contains(xt.GencVisible)
    }.map(_.id)
    assert(removedIds.map(_.name) == Set("ticks", "limit", "increment", "data"))

    val after = new Summary(xlang.GencVisibleDefinitions(xt, forGenC = false).extract(symbols)._1)

    assert(after.flagged.isEmpty, "definitions are still @gencVisible")
    assert(after.externWithBody.isEmpty, "@extern functions still have a body")

    // The @ignore @gencVisible definitions are removed, with their accessors and their uses
    for (name <- Seq("limit", "increment")) assert(!after.hasFunction(name), s"$name is not removed")
    assert(after.fieldsOf("Counter") == Seq("count", "id"))
    assert(!after.fieldsOf("LArray").contains("data"))
    assert(after.used.forall(id => !removedIds(id)), "removed definitions are still used")
    assert(after.counterArities.nonEmpty && after.counterArities.forall(_ == 2))

    // The @extern @gencVisible functions are reduced to their contract
    for (name <- gencVisibleExterns) {
      val (flags, _) = after.function(name)
      assert(flags.contains(xt.Extern), s"$name is not @extern")
      assert(!after.hasBody(name), s"$name has a body")
    }
    val xt.Ensuring(_, _) = after.function("twice")._2: @unchecked
  }

  test("The @gencVisible definitions remain after the phase, for GenC") {
    val after = new Summary(xlang.GencVisibleDefinitions(xt, forGenC = true).extract(symbols)._1)

    for (name <- Seq("limit", "increment")) assert(after.hasFunction(name), s"$name is removed")
    assert(after.fieldsOf("Counter") == Seq("ticks", "count", "id"))
    assert(after.fieldsOf("LArray").contains("data"))
    assert(after.counterArities.nonEmpty && after.counterArities.forall(_ == 3))

    // GenC compiles the bodies of the @extern @gencVisible functions, which are no longer @extern
    for (name <- gencVisibleExterns) {
      val (flags, _) = after.function(name)
      assert(!flags.contains(xt.Extern), s"$name is @extern")
      assert(after.hasBody(name), s"$name has no body")
    }
    assert(after.function("plain")._1.contains(xt.Extern))
  }

  test("The phase leaves the symbols without @gencVisible definitions as they are") {
    // The library has @gencVisible definitions (those of LArray), which are thus left out
    val plain = xt.NoSymbols.withFunctions(Seq(symbols.functions.values.find(_.id.name == "plain").get))
    assert(new Summary(plain).flagged.isEmpty)
    assert(xlang.GencVisibleDefinitions(xt, forGenC = false).extract(plain)._1 eq plain)
    assert(xlang.GencVisibleDefinitions(xt, forGenC = true).extract(plain)._1 eq plain)
  }

  test("Nothing @gencVisible reaches the end of the verification pipeline") {
    val run = verification.VerificationComponent.run(extraction.pipeline)
    val finalSymbols = run.extract(symbols)._1
    import stainless.trees._

    val functions = finalSymbols.functions.values.toSeq
    for (name <- Seq("limit", "increment"))
      assert(!functions.exists(_.id.name == name), s"$name reaches verification")
    assert(!finalSymbols.sorts.values.flatMap(_.constructors).flatMap(_.fields).exists { vd =>
      vd.id.name == "ticks" || vd.id.name == "data"
    }, "@ignore @gencVisible fields reach verification")

    // The assertions of the bodies that only GenC compiles are not verified
    for (name <- Seq("double", "get")) {
      val fds = functions.filter(_.id.name == name)
      assert(fds.nonEmpty, s"No function $name")
      for (fd <- fds) assert(!exprOps.exists {
        case _: Assert => true
        case _ => false
      }(fd.fullBody), s"the body of $name reaches verification")
    }
  }
}
