/* Copyright 2009-2026 EPFL, Lausanne */

package stainless

import extraction.xlang.XLangIO
import frontend.{optBatchedProgram, optExportXLang, optImportXLang}
import inox.collections.*
import org.scalatest.funsuite.AnyFunSuite

import java.nio.file.{Files, Path}

class XLangFrontendSuite extends AnyFunSuite {
  private def run(files: Seq[Path], options: inox.OptionValue[?]*): AbstractReport[?] = {
    val ctx = TestContext(inox.Options(options :+ inox.optSelectedSolvers(OrderedSet("princess"))))
    val compiler = frontend.build(ctx, files.map(_.toString), Main.factory)
    compiler.run()
    compiler.join()
    compiler.getReport.get
  }

  test("split and batched verification of saved XLang, without the Scala sources") {
    val dir = Files.createTempDirectory("stainless-xlang")
    val defs = dir.resolve("Defs.scala")
    val users = dir.resolve("Users.scala")
    val file = dir.resolve("program.xlang")
    try {
      Files.writeString(defs, """object Defs {
        |  case class Box(value: BigInt)
        |  def inc(b: Box): BigInt = b.value + 1
        |}""".stripMargin)
      Files.writeString(users, """import stainless.lang.*
        |object Users {
        |  import Defs.*
        |  def good(x: BigInt): BigInt = inc(Box(x)).ensuring(_ > x)
        |  def bad(x: BigInt): BigInt = inc(Box(x)).ensuring(_ > x + 1)
        |}""".stripMargin)
      val direct = run(Seq(defs, users), optExportXLang(file.toString))
      assert(direct.stats.invalid == 1 && direct.stats.valid >= 1 && direct.stats.unknown == 0)
      Files.delete(defs)
      Files.delete(users)
      val text = Files.readString(file)
      assert(XLangIO.write(XLangIO.read(text)) == text)
      def outcomes(r: AbstractReport[?]) =
        r.annotatedRows.map(row => (row.id.fullName, row.pos, row.level)).sortBy(_._1)
      for (batched <- Seq(false, true)) {
        val replay = run(Seq(), optImportXLang(file.toString), optBatchedProgram(batched))
        assert(outcomes(replay) == outcomes(direct))
      }
    } finally {
      Seq(file, users, defs, dir).foreach(Files.deleteIfExists)
    }
  }

  test("GenC receives the same imperative program, including units read from TASTy") {
    val dir = Files.createTempDirectory("stainless-xlang-c")
    val source = dir.resolve("Export.scala")
    val snapshot = dir.resolve("array.xlang")
    val c = dir.resolve("array.c")
    val h = dir.resolve("array.h")
    val gen = inox.FlagOptionDef("genc", false)(true)
    val output = genc.optOutputFile(c.toString)
    try {
      Files.writeString(source, """import stainless.annotation.*
        |import stainless.lang.*
        |import stainless.io.*
        |object Export {
        |  @cCode.`export` def demo(x: Int): Int = {
        |    @ghost implicit val state = newState
        |    var y = x
        |    if (x < 0) y = 0
        |    StdOut.print(y)
        |    y
        |  }
        |}""".stripMargin)
      assert(run(Seq(source), optExportXLang(snapshot.toString), gen, output).isSuccess)
      val text = Files.readString(snapshot)
      assert(text.contains("(let-var ") && text.contains("(assign "))
      assert(XLangIO.read(text).exists(u => !u.unit.isMain))
      val expected = Seq(c, h).map(Files.readString(_))
      Seq(source, c, h).foreach(Files.delete(_))
      assert(run(Seq(), optImportXLang(snapshot.toString), gen, output).isSuccess)
      assert(Seq(c, h).map(Files.readString(_)) == expected)
    } finally {
      Seq(source, snapshot, c, h, dir).foreach(Files.deleteIfExists)
    }
  }

  test("bad input and mixed input do not verify or overwrite an earlier export") {
    val input = Files.createTempFile("broken", ".xlang")
    val output = Files.createTempFile("existing", ".xlang")
    try {
      Files.writeString(input, "(stainless-program 1 xlang (files) (symbols) (identifiers) (unit")
      Files.writeString(output, "previous")
      intercept[extraction.ExtractionFailed] {
        run(Seq(), optImportXLang(input.toString), optExportXLang(output.toString))
      }
      assert(Files.readString(output) == "previous")
      intercept[extraction.ExtractionFailed] {
        run(Seq(input), optImportXLang(input.toString))
      }
    } finally {
      Files.deleteIfExists(input)
      Files.deleteIfExists(output)
    }
  }
}
