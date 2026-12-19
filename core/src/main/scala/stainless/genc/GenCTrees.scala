/* Copyright 2009-2026 EPFL, Lausanne */

package stainless.genc

import java.nio.file.{Files, Path}
import stainless.extraction.xlang.XLangIO

/** Snapshot each phase before the next phase can mutate any definitions.
  * IR function and class references use the same identifiers as the definition
  * lists, so a recursive call never recursively serializes its own definition.
  */
private[genc] object GenCTrees {
  def exportPhase(dir: String, name: String, result: Any)(using ctx: inox.Context): Unit = {
    val printer = new Printer
    result match {
      case p: ir.IR#Prog => printer.program(p)
      case p: CAST.Prog => printer.value(p)
      case _ => return // phases before Scala2IR
    }
    val file = Path.of(dir).resolve(name + ".genc")
    try {
      Files.createDirectories(file.getParent)
      Files.writeString(file, s"(stainless-genc 1 $name\n${printer.out})\n")
    } catch {
      case e: java.io.IOException =>
        ctx.reporter.fatalError(s"Cannot write GenC snapshot $file: ${e.getMessage}")
    }
  }

  private class Printer {
    val out = new StringBuilder

    private def list(xs: IterableOnce[?]): Unit = {
      out += '('
      val it = xs.iterator
      while (it.hasNext) {
        value(it.next())
        if (it.hasNext) out += ' '
      }
      out += ')'
    }

    private def node(p: Product): Unit = {
      out += '('
      out ++= p.productPrefix
      p.productIterator.foreach { field =>
        out += ' '
        value(field)
      }
      out += ')'
    }

    def program(p: ir.IR#Prog): Unit = {
      out ++= "(Prog "
      value(p.decls)
      out ++= " ("
      p.functions.foreach { f => out += '\n'; node(f) }
      out ++= ") ("
      p.classes.foreach { c => out += '\n'; node(c) }
      out ++= "))"
    }

    def value(x: Any): Unit = x match {
      case f: ir.IR#FunDef => value(f.id)
      case c: ir.IR#ClassDef => value(c.id)
      case CAST.Id(name) => value(name)
      case s: String => XLangIO.appendQuoted(out, s)
      case c: Char => out ++= c.toInt.toString
      case _: Int | _: BigInt | _: Boolean => out ++= x.toString
      case xs: Iterable[?] => list(xs)
      case opt: Option[?] => list(opt)
      case pair: Tuple2[?, ?] => list(pair.productIterator)
      case p: Product => node(p)
      case _ => throw new IllegalArgumentException(s"Unsupported GenC field: $x")
    }
  }
}
