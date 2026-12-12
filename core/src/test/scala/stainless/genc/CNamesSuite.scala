/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package genc

import CNames.{Definition, Path}
import org.scalatest.funsuite.AnyFunSuite

class CNamesSuite extends AnyFunSuite:

  private def definition(path: String, types: Seq[Path | String] = Seq.empty, keepsName: Boolean = false): Definition =
    Definition(pathOf(path), types, keepsName)

  private def pathOf(path: String): Path =
    val names: Seq[String] = path.split('.').toSeq
    Path(names.last, names.init)

  private def names(definitions: Definition*): Seq[String] = CNames.names(definitions, CNames.keywords)

  test("A definition has its source name when no other definition has it"):
    assert(names(definition("pkg.A.f"), definition("pkg.B.g")) == Seq("f", "g"))

  test("The definitions that have the same name are all qualified by the definitions that enclose them"):
    assert(names(definition("C.P"), definition("D.P"), definition("D.Q")) == Seq("C_P", "D_P", "Q"))

  test("The names do not depend on the order of the definitions"):
    assert(names(definition("D.Q"), definition("D.P"), definition("C.P")) == Seq("Q", "D_P", "C_P"))

  test("A definition is qualified by as few enclosing definitions as it takes"):
    val result: Seq[String] = names(definition("a.X.f"), definition("b.X.f"), definition("c.Y.f"))
    assert(result == Seq("a_X_f", "b_X_f", "Y_f"))

  test("A definition that keeps its name is not qualified, and the others are"):
    val result: Seq[String] = names(definition("Helper.step"), definition("Api.step", keepsName = true))
    assert(result == Seq("Helper_step", "step"))

  test("Two definitions that keep their names can have the same name"):
    val result: Seq[String] = names(definition("A.f", keepsName = true), definition("B.f", keepsName = true))
    assert(result == Seq("f", "f"))

  test("A definition that has a reserved name is qualified, or numbered when nothing encloses it"):
    assert(names(definition("A.register"), definition("while")) == Seq("A_register", "while_1"))
    assert(CNames.names(Seq(definition("A.remove")), CNames.reserved(Seq("stdio.h"))) == Seq("A_remove"))
    assert(CNames.names(Seq(definition("A.remove")), CNames.reserved(Seq("string.h"))) == Seq("remove"))

  test("The definitions that their paths do not tell apart are numbered"):
    assert(names(definition("A.f"), definition("A.f")) == Seq("f", "f_1"))
    assert(names(definition("A.f"), definition("A.f"), definition("B.f")) == Seq("A_f", "A_f_1", "B_f"))

  test("A number is not added to the name of a definition that keeps it"):
    assert(names(definition("A.f"), definition("A.f", keepsName = true)) == Seq("f_1", "f"))

  test("The names of the instantiations end with the names of their types"):
    val swapInt: Definition = definition("A.swap", Seq("int32"))
    val swapLong: Definition = definition("A.swap", Seq("int64"))
    assert(names(swapInt, swapLong) == Seq("swap_int32", "swap_int64"))

  test("The names of the instantiations use the names of the classes"):
    val boxOfC: Definition = definition("Box", Seq(pathOf("C.P")))
    val boxOfD: Definition = definition("Box", Seq(pathOf("D.P")))
    val result: Seq[String] = names(definition("C.P"), definition("D.P"), boxOfC, boxOfD)
    assert(result == Seq("C_P", "D_P", "Box_C_P", "Box_D_P"))

  test("The instantiations of two definitions are only qualified when their names clash"):
    val swapOfC: Definition = definition("C.swap", Seq("int32"))
    assert(names(swapOfC, definition("D.swap", Seq("int64"))) == Seq("swap_int32", "swap_int64"))
    val all: Seq[String] = names(swapOfC, definition("D.swap", Seq("int64")), definition("D.swap", Seq("int32")))
    assert(all == Seq("C_swap_int32", "D_swap_int64", "D_swap_int32"))

  test("The names are distinct even when a source name looks like a numbered one"):
    val result: Seq[String] = names(definition("A.f"), definition("A.f"), definition("B.f_1"))
    assert(result.distinct.size == 3)

  test("The characters that C identifiers cannot have are replaced"):
    assert(CNames.clean("<init>$default$2") == "_init__default_2")
    assert(CNames.clean("2d") == "_d")
    assert(names(definition("A.+")) == Seq("_"))

  test("The allocator gives the first free name"):
    val allocator: CNames.Allocator = new CNames.Allocator(Seq("x", "x_2"))
    assert(Seq(allocator("x"), allocator("x"), allocator("y"), allocator("x")) == Seq("x_1", "x_3", "y", "x_4"))

  test("The reserved names are the keywords and the names of the included standard headers"):
    val reserved: Set[String] = CNames.reserved(Seq("stdio.h", "inttypes.h", "project.h"))
    assert(Seq("while", "typeof", "remove", "printf", "FILE", "EOF", "PRId32", "int32_t").forall(reserved))
    assert(!reserved("abs") && !reserved("strlen") && !reserved("project"))
    assert(CLibrary.names("tgmath.h")("sqrtf") && CLibrary.names("tgmath.h")("creall"))
    assert(CLibrary.names("project.h").isEmpty)
