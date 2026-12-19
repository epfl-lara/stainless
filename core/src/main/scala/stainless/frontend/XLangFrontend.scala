/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package frontend

import extraction.xlang.{XLangIO, trees as xt}

import java.nio.file.{Files, Path, StandardCopyOption}
import scala.collection.mutable.ArrayBuffer
import scala.util.control.NonFatal

object optExportXLang extends inox.OptionDef[String] {
  val name = "export-xlang"
  val default = ""
  val usageRhs = "FILE"
  val parser = (s: String) => Option(s).filter(_.nonEmpty)
}

object optImportXLang extends inox.OptionDef[String] {
  val name = "import-xlang"
  val default = ""
  val usageRhs = "FILE"
  val parser = (s: String) => Option(s).filter(_.nonEmpty)
}

/** Replay the same callbacks as the Scala frontend, including units extracted from TASTy.
  * Decode the whole file before submitting any definitions.
  */
private[frontend] class XLangFrontend(ctx: inox.Context, path: String, cb: CallBack)
    extends ThreadedFrontend(cb, ctx) {
  val sources = Seq(path)
  protected def initRun(): Unit = ()
  protected def onEnd(): Unit = ()
  protected def onStop(thread: Thread): Unit = thread.join()

  protected def onRun(): Unit = {
    val units = try XLangIO.read(Files.readString(Path.of(path))) catch {
      case NonFatal(e) =>
        ctx.reporter.error(s"Cannot read XLang program '$path': ${e.getMessage}")
        return // endExtractions will see the error
    }
    units.foreach(u => callback(u.file, u.unit, u.classes, u.functions, u.typeDefs))
  }
}

/** Capture units before either callback runs preprocessing. A failed extraction
  * must not replace a previous snapshot with a partial one.
  */
private[frontend] class XLangExport(ctx: inox.Context, path: String, underlying: CallBack) extends CallBack {
  private val units = ArrayBuffer.empty[XLangIO.UnitData]

  def beginExtractions(): Unit = {
    units.clear()
    underlying.beginExtractions()
  }

  def apply(file: String, unit: xt.UnitDef, classes: Seq[xt.ClassDef], functions: Seq[xt.FunDef],
            typeDefs: Seq[xt.TypeDef]): Unit = {
    units += XLangIO.UnitData(file, unit, classes, functions, typeDefs)
    underlying(file, unit, classes, functions, typeDefs)
  }

  def endExtractions(): Unit = {
    if (ctx.reporter.errorCount == 0) {
      try {
        val output = Path.of(path).toAbsolutePath.normalize()
        if (units.exists(u => Path.of(u.file).toAbsolutePath.normalize() == output))
          throw new IllegalArgumentException("output would overwrite a source file")
        val text = XLangIO.write(units.toSeq)
        val tmp = Files.createTempFile(output.getParent, ".xlang-", ".tmp")
        try {
          Files.writeString(tmp, text)
          Files.move(tmp, output, StandardCopyOption.REPLACE_EXISTING)
        } finally Files.deleteIfExists(tmp)
        ctx.reporter.info(s"Wrote XLang program to $path")
      } catch {
        case NonFatal(e) => ctx.reporter.error(s"Cannot write XLang program '$path': ${e.getMessage}")
      }
    }
    units.clear()
    underlying.endExtractions()
  }

  def stop(): Unit = underlying.stop()
  def join(): Unit = underlying.join()
  def getReport: Option[AbstractReport[?]] = underlying.getReport
}
