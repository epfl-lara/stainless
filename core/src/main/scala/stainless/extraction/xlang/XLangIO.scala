/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.MutableOrderedMap
import inox.utils.{NoPosition, OffsetPosition, RangePosition}
import stainless.ast.{Symbol, SymbolIdentifier}

import java.io.File
import scala.collection.immutable.BitSet

/** A snapshot of the frontend callback arguments, before filtering, recovery or lowering.
  * The SMT-LIB-style syntax is structural: even expressions that Inox's SMT printer
  * would simplify or encode have their own constructors here.
  */
object XLangIO {
  case class UnitData(file: String, unit: trees.UnitDef, classes: Seq[trees.ClassDef],
                      functions: Seq[trees.FunDef], typeDefs: Seq[trees.TypeDef])

  def write(units: Seq[UnitData]): String = new Printer().program(units)
  def read(text: String): Seq[UnitData] = new XLangReader(text).program()

  private[stainless] def appendQuoted(out: StringBuilder, s: String): Unit = {
    out += '"'
    s.foreach {
      case '"' => out ++= "\"\""
      case c if c == '\\' || c.isControl || c.isSurrogate =>
        out ++= "\\u{" ++= c.toInt.toHexString += '}'
      case c => out += c
    }
    out += '"'
  }

  private class Printer {
    // Names are diagnostic. References are document-local and shared across units.
    private val ids = MutableOrderedMap.empty[Identifier, String]
    private val symbols = MutableOrderedMap.empty[Symbol, String]
    private val files = MutableOrderedMap.empty[File, String]
    private val out = new StringBuilder
    private var lineStart = 0

    private def newline(indent: Int): Unit = {
      out += '\n'
      lineStart = out.length
      out ++= "  " * indent.min(24)
    }

    private def string(s: String): Unit = appendQuoted(out, s)

    private def list(xs: IterableOnce[?], indent: Int): Unit = {
      out += '('
      val it = xs.iterator
      var first = true
      while (it.hasNext) {
        val item = it.next()
        item match {
          case _: trees.FunDef | _: trees.ClassDef | _: trees.TypeDef => newline(indent + 1)
          case _ if !first && out.length - lineStart > 88 => newline(indent + 1)
          case _ if !first => out += ' '
          case _ => ()
        }
        value(item, indent + 1)
        first = false
      }
      out += ')'
    }

    private def value(x: Any, indent: Int): Unit = x match {
      case id: Identifier => out ++= ids.getOrElseUpdate(id, s"i!${ids.size}")
      case s: String => string(s)
      case c: Char => out ++= c.toInt.toString
      case _: Int | _: Boolean | _: BigInt => out ++= x.toString
      case bits: BitSet =>
        out ++= "#b"
        for (i <- bits.lastOption.getOrElse(1) to 1 by -1) out += (if (bits(i)) '1' else '0')
      case xs: Seq[?] => list(xs, indent)
      case opt: Option[?] => list(opt, indent)
      case p: Tuple2[?, ?] => list(p.productIterator, indent)
      // The only map in the syntax is LargeArray's index-to-element map.
      case m: Map[?, ?] => list(m.toSeq.sortBy(_._1.asInstanceOf[Int]), indent)
      case _ =>
        val node = XLangNodes.byClass.getOrElse(x.getClass,
          throw new IllegalArgumentException(s"Unsupported XLang constructor ${x.getClass.getName}"))
        out += '('
        out ++= node.tag
        node.fields(x).productIterator.foreach { field =>
          if (out.length - lineStart > 88 || (field.isInstanceOf[trees.Expr] && x.isInstanceOf[trees.FunDef]))
            newline(indent + 1)
          else out += ' '
          value(field, indent + 1)
        }
        x match {
          case t: trees.Tree if !node.singleton && t.getPos != NoPosition =>
            val pos = t.getPos
            val file = files.getOrElseUpdate(pos.file, s"f!${files.size}")
            out ++= s" :pos ($file "
            pos match {
              case p: OffsetPosition => out ++= s"${p.line} ${p.col} ${p.point}"
              case p: RangePosition =>
                out ++= s"${p.lineFrom} ${p.colFrom} ${p.pointFrom} ${p.lineTo} ${p.colTo} ${p.pointTo}"
              case _ => throw new IllegalArgumentException("Unknown source position")
            }
            out += ')'
          case _ => ()
        }
        out += ')'
    }

    def program(units: Seq[UnitData]): String = {
      // Print the body first so the tables are in first-occurrence order.
      units.foreach { u =>
        newline(1)
        out ++= "(unit "
        string(u.file)
        for (field <- Seq(u.unit, u.classes, u.functions, u.typeDefs)) {
          newline(2)
          value(field, 2)
        }
        out += ')'
      }
      val body = out.result()
      out.clear()
      out ++= "(stainless-program 1 xlang\n  (files"
      files.foreach { (file, ref) =>
        out ++= s"\n    ($ref "
        string(file.getPath)
        out += ')'
      }
      out ++= ")\n  (symbols"
      ids.keysIterator.foreach {
        case id: SymbolIdentifier if !symbols.contains(id.symbol) =>
          val ref = s"s!${symbols.size}"
          symbols(id.symbol) = ref
          newline(2)
          out ++= s"($ref "
          list(id.symbol.path, 2)
          out += ')'
        case _ => ()
      }
      out ++= ")\n  (identifiers"
      ids.foreach { (id, ref) =>
        out ++= s"\n    ($ref "
        string(id.name)
        out ++= s" ${id.id}"
        id match {
          case sid: SymbolIdentifier => out += ' ' ++= symbols(sid.symbol)
          case _ => ()
        }
        out += ')'
      }
      out += ')' ++= body ++= ")\n"
      out.result()
    }
  }
}
