/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*
import inox.utils.{OffsetPosition, RangePosition}
import org.scalatest.funsuite.AnyFunSuite
import stainless.ast.{Symbol, SymbolIdentifier}
import stainless.utils.XLangSerializer

class XLangIOSuite extends AnyFunSuite {
  import trees.*
  import XLangIO.*

  test("all XLang tree and flag constructors registered for the binary cache have text codecs") {
    class Registry extends XLangSerializer(trees) {
      def classes = classSerializers.keySet
    }
    val expected = new Registry().classes.filter(c =>
      classOf[Tree].isAssignableFrom(c) || classOf[Flag].isAssignableFrom(c))
    assert(expected.diff(XLangNodes.byClass.keySet).isEmpty)
  }

  private def unit(f: FunDef): UnitData = {
    val module = ModuleDef(FreshIdentifier("M"), Seq(), Seq(), Seq(f.id), Seq(), Seq())
    UnitData("a.scala", UnitDef(FreshIdentifier("U"), Seq(), Seq(), Seq(module), true), Seq(), Seq(f), Seq())
  }

  test("identifiers, distinct overrides sharing a symbol, flags and positions span units") {
    val symbol = Symbol.fromPath(Seq("pkg", "name.with.dot", "f"))
    val f = SymbolIdentifier(symbol)
    val g = f.freshen
    val a = ValDef.fresh("x$u0024plus", IntegerType())
    val b = ValDef.fresh("x$u0024plus", IntegerType())
    val pos = OffsetPosition(3, 7, 40, new java.io.File("a.scala"))
    val range = RangePosition(3, 8, 41, 3, 11, 44, pos.file)
    val fd = new FunDef(f, Seq(), Seq(a, b), IntegerType(), Plus(a.toVariable, b.toVariable).setPos(range),
      Seq(GencVisible, Derived(Some(g)), Annotation("abc", Seq(StringLiteral("xyz"))))).setPos(pos)
    val gd = new FunDef(g, Seq(), Seq(), IntegerType(),
      FunctionInvocation(f, Seq(), Seq(IntegerLiteral(1), IntegerLiteral(2))), Seq())
    val text = write(Seq(unit(fd), unit(gd)))
    val result = read("; test\n" + text)
    assert(write(result) == text)
    val Seq(x, y) = result.map(_.functions.head): @unchecked
    assert(x.id != f && x.id != y.id)
    assert(x.id.asInstanceOf[SymbolIdentifier].symbol == y.id.asInstanceOf[SymbolIdentifier].symbol)
    assert(x.id.asInstanceOf[SymbolIdentifier].symbol.path == symbol.path)
    assert(x.params.head.id != x.params.last.id)
    assert(x.params.head.id.name == a.id.name)
    assert(x.fullBody == Plus(x.params.head.toVariable, x.params.last.toVariable))
    assert(x.getPos == pos && x.fullBody.getPos == range)
    assert(x.flags.contains(Derived(Some(y.id))))
    assert(y.fullBody.asInstanceOf[FunctionInvocation].id == x.id)
    assert(result.head.unit.modules.head.functions == Seq(x.id))
    assert(read(text).head.functions.head.id != x.id)
  }

  test("exact literals, maps, patterns, loop contracts, and quoted text") {
    val message = "lambda λ;() \"\n\\u{42} " + 0xd800.toChar
    val big = IntegerLiteral(-(BigInt(1) << 125))
    val str = StringLiteral(Seq(0x1f600, 0xd800, 0xdc00))
    val array = LargeArray(OrderedMap(42 -> big, 2 -> IntegerLiteral(0)), big, Int32Literal(50), IntegerType())
    val m = FiniteMap(Seq((str, big)), big, StringType(), IntegerType())
    val cases = Seq(MatchCase(LiteralPattern(None, CharLiteral('"')), Some(BooleanLiteral(true)), str))
    val loop = While(BooleanLiteral(false), UnitLiteral(), Some(BooleanLiteral(true)), None, Seq(Ghost))
    val body = Block(Seq(big, str, array, m, loop, BVLiteral(false, BigInt(255), 8), Int64Literal(-8L),
      FPLiteral.minusZero(11, 53), RoundNearestTiesToEven, MatchExpr(CharLiteral('"'), cases)),
      Assert(BooleanLiteral(true), Some(message), UnitLiteral()))
    val data = unit(new FunDef(FreshIdentifier("test"), Seq(), Seq(), UnitType(), body, Seq()))
    val text = write(Seq(data.copy(file = message)))
    val decoded = read(text)
    assert(decoded.head.file == message)
    assert(decoded.head.functions.head.fullBody == body)
    assert(write(decoded) == text)
  }

  test("malformed snapshots fail at the reader, including wrong types inside sequences") {
    val good = """(stainless-program 1 xlang (files) (symbols) (identifiers (i!0 "U" 0))
                 |  (unit "u" (unit-def i!0 () () () true) () () ()))""".stripMargin
    assert(read(good).head.unit.isMain)
    for (bad <- Seq(good.replace("1 xlang", "2 xlang"), good.replace("unit-def", "missing"),
      good.replace("i!0 ()", "i!1 ()"), good.replace("() () () true", "((Bool)) () () true"),
      good.replace("true", "true false"), good.dropRight(1), good + " extra",
      good.replace("(identifiers", """(identifiers (i!0 "dup" 0)"""))) {
      val error = intercept[IllegalArgumentException](read(bad))
      assert(error.getMessage.contains("XLang at"))
    }
    val data = unit(new FunDef(FreshIdentifier("f"), Seq(), Seq(), UnitType(), UnitLiteral(), Seq()))
    intercept[IllegalArgumentException](read(write(Seq(data, data))))
  }
}
