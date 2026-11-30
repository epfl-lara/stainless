/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import org.scalatest.funsuite.AnyFunSuite

class SerializationSuite extends AnyFunSuite:

  private val xt: extraction.xlang.trees.type = extraction.xlang.trees

  /** Exposes the classes that Inox registers a serializer for. */
  private class InoxRegistry extends inox.utils.InoxSerializer(xt):
    def classes: Set[Class[?]] = classSerializers.keySet

  /** Exposes the identifiers of the class serializers of `XLangSerializer`,
   *  which include those of its ancestors.
   */
  private class XLangRegistry extends XLangSerializer(xt):
    def identifiers: Map[Class[?], Int] = classSerializers.view.mapValues(_.id).toMap

  test("The classes that Stainless registers have distinct serializer identifiers"):
    val registered: Map[Class[?], Int] = XLangRegistry().identifiers -- InoxRegistry().classes
    val shared: Map[Int, Iterable[String]] = registered.groupMap(_._2)(_._1.getName).filter(_._2.sizeIs > 1)
    assert(shared.isEmpty)

  test("The flags `SizeOf` and `IsPlaceholder` are read back as they were written"):
    val serializer = Serializer(xt)
    import serializer.{given, *}
    val sizeOf: xt.Tree = xt.Variable(FreshIdentifier("x"), xt.BooleanType(), Seq(xt.SizeOf(FreshIdentifier("s"))))
    val placeholder: xt.Tree = xt.Variable(FreshIdentifier("x"), xt.BooleanType(), Seq(xt.IsPlaceholder))
    assert(deserialize[xt.Tree](serialize(sizeOf)) == sizeOf)
    assert(deserialize[xt.Tree](serialize(placeholder)) == placeholder)
