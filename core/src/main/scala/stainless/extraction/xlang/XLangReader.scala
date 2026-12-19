/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*
import inox.utils.{OffsetPosition, RangePosition}
import stainless.ast.{Symbol, SymbolIdentifier}
import stainless.termination.TerminationReport

import java.io.File
import scala.collection.immutable.BitSet
import scala.reflect.ClassTag

/** Read one document, checking field types and arities before handing it to the frontend.
  * Consume S-expressions directly, without building a second, untyped tree.
  */
private[xlang] final class XLangReader(text: String) {
  import XLangIO.UnitData

  private var index = 0
  private def fail(message: String): Nothing = {
    val line = text.take(index).count(_ == '\n') + 1
    val col = index - text.lastIndexOf('\n', index - 1)
    throw new IllegalArgumentException(s"XLang at $line:$col: $message")
  }

  private def skip(): Unit = {
    while (index < text.length && (text(index).isWhitespace || text(index) == ';')) {
      if (text(index) == ';') while (index < text.length && text(index) != '\n') index += 1
      else index += 1
    }
  }

  private def nextIs(c: Char): Boolean = {
    skip()
    index < text.length && text(index) == c
  }

  private def expect(c: Char): Unit = {
    if (!nextIs(c)) fail(s"expected '$c'")
    index += 1
  }

  private def atom(): String = {
    skip()
    val start = index
    while (index < text.length && !text(index).isWhitespace && !"();\"".contains(text(index))) index += 1
    if (start == index) fail("expected an atom")
    text.substring(start, index)
  }

  private def expect(s: String): Unit = {
    val found = atom()
    if (s != found) fail(s"expected '$s', found '$found'")
  }

  private def string(): String = {
    expect('"')
    val result = new StringBuilder
    while (index < text.length) {
      val c = text(index)
      index += 1
      if (c == '"') {
        if (index == text.length || text(index) != '"') return result.result()
        index += 1
        result += '"'
      } else if (c == '\\') {
        val end = text.indexOf('}', index)
        if (!text.startsWith("u{", index) || end < index + 3 || end > index + 6)
          fail("invalid UTF-16 escape")
        val hex = text.substring(index + 2, end)
        if (!hex.forall(c => Character.digit(c, 16) >= 0)) fail("invalid UTF-16 escape")
        result += Integer.parseInt(hex, 16).toChar
        index = end + 1
      } else result += c
    }
    fail("unterminated string")
  }

  private def int(): Int = atom().toIntOption.getOrElse(fail("expected an Int"))

  private def list[A](item: => A): Seq[A] = {
    expect('(')
    val result = Vector.newBuilder[A]
    while (!nextIs(')')) result += item
    expect(')')
    result.result()
  }

  private def table[A](name: String)(item: => A): Map[String, A] = {
    expect('(')
    expect(name)
    val result = MutableOrderedMap.empty[String, A]
    while (!nextIs(')')) {
      expect('(')
      val key = atom()
      if (result.contains(key)) fail(s"duplicate $name entry '$key'")
      result(key) = item
      expect(')')
    }
    expect(')')
    result.toOrderedMap
  }

  private def ref[A](entries: Map[String, A]): A = {
    val key = atom()
    entries.getOrElse(key, fail(s"unknown reference '$key'"))
  }

  expect('(')
  expect("stainless-program")
  expect("1")
  expect("xlang")
  private val files = table("files")(new File(string()))
  private val symbols = table("symbols") {
    val path = list(string())
    if (path.isEmpty) fail("empty symbol path")
    Symbol.fromPath(path)
  }
  private val identifiers = table("identifiers") {
    // Never restore a document-supplied JVM global id. The names are already decoded,
    // so quote dollar signs for FreshIdentifier's Scala name decoder.
    val name = string()
    val id = FreshIdentifier.forceId(name.replace("$", "$u0024"), int())
    if (nextIs(')')) id else new SymbolIdentifier(id, ref(symbols))
  }

  private def node[A: ClassTag](): A = {
    expect('(')
    val tag = atom()
    val entry = XLangNodes.byTag.getOrElse(tag, fail(s"unknown constructor '$tag'"))
    val cls = summon[ClassTag[A]].runtimeClass
    if (!cls.isAssignableFrom(entry.cls)) fail("expected " + cls.getSimpleName + s", found '$tag'")
    val result = entry.read(this)
    result match {
      case trees.BVLiteral(_, bits, width) if width <= 0 || bits.lastOption.exists(_ > width) =>
        fail("invalid bit-vector literal width")
      case trees.FPLiteral(e, s, bits) if e <= 0 || s <= 0 || bits.lastOption.exists(_ > e.toLong + s) =>
        fail("invalid floating-point literal width")
      case t: trees.Tree if !entry.singleton && nextIs(':') =>
        expect(":pos")
        expect('(')
        val file = ref(files)
        val (line, col, point) = (int(), int(), int())
        if (nextIs(')')) t.setPos(OffsetPosition(line, col, point, file))
        else t.setPos(RangePosition(line, col, point, int(), int(), int(), file))
        expect(')')
      case _ => ()
    }
    expect(')')
    result.asInstanceOf[A]
  }

  def program(): Seq[UnitData] = {
    // The callbacks combine definitions by id. Reject duplicates instead of silently
    // verifying only the last definition with that id.
    val seen = scala.collection.mutable.LinkedHashSet.empty[Identifier]
    def definitions[A <: trees.Definition : ClassTag](): Seq[A] = list {
      val d = node[A]()
      if (!seen.add(d.id)) fail(s"duplicate definition of '${d.id.name}'")
      d
    }
    val units = Vector.newBuilder[UnitData]
    while (!nextIs(')')) {
      expect('(')
      expect("unit")
      units += UnitData(string(), node[trees.UnitDef](), definitions[trees.ClassDef](),
        definitions[trees.FunDef](), definitions[trees.TypeDef]())
      expect(')')
    }
    expect(')')
    skip()
    if (index != text.length) fail("trailing input")
    units.result()
  }
}

private[xlang] object XLangReader {
  /** Field readers are selected statically, including the element types of nested lists. */
  trait Read[A] {
    def apply(in: XLangReader): A
  }

  given Read[String] = _.string()
  given Read[Int] = _.int()
  given Read[BigInt] = in => {
    val n = in.atom()
    try BigInt(n) catch { case _: NumberFormatException => in.fail("expected an integer") }
  }
  given Read[Boolean] = in => in.atom() match {
    case "true" => true
    case "false" => false
    case _ => in.fail("expected a Boolean")
  }
  given Read[Char] = in => {
    val n = in.int()
    if (!n.isValidChar) in.fail("expected a character code")
    n.toChar
  }
  given Read[BitSet] = in => {
    val s = in.atom()
    if (!s.startsWith("#b") || s.length < 3 || !s.drop(2).forall(c => c == '0' || c == '1'))
      in.fail("expected binary digits")
    BitSet.fromSpecific((2 until s.length).collect { case i if s(i) == '1' => s.length - i })
  }
  given Read[Identifier] = in => in.ref(in.identifiers)
  given [A <: (trees.Tree | trees.Flag | TerminationReport.Status) : ClassTag]: Read[A] =
    in => in.node[A]()

  given [A](using read: Read[A]): Read[Seq[A]] = in => in.list(read(in))
  given [A](using read: Read[A]): Read[Option[A]] = in => {
    in.expect('(')
    val result = if (in.nextIs(')')) None else Some(read(in))
    in.expect(')')
    result
  }
  given [A, B](using a: Read[A], b: Read[B]): Read[(A, B)] = in => {
    in.expect('(')
    val pair = (a(in), b(in))
    in.expect(')')
    pair
  }
  given Read[Map[Int, trees.Expr]] = in => {
    val entries = in.list(summon[Read[(Int, trees.Expr)]](in))
    val map = entries.toOrderedMap
    if (map.size != entries.size) in.fail("duplicate large array index")
    map
  }

  trait Fields[T <: Tuple] {
    def apply(in: XLangReader): T
  }
  given Fields[EmptyTuple] = _ => EmptyTuple
  given [H, T <: Tuple](using head: Read[H], tail: Fields[T]): Fields[H *: T] =
    in => head(in) *: tail(in)
}
