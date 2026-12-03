/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import inox.utils.{NoPosition, OffsetPosition, Position, RangePosition}

/** How the values of type `A` are written in the JSON reports. */
trait JsonWriter[A]:
  def write(a: A): ujson.Value

/** The writers of the basic types, and of some stainless/inox data. */
object JsonWriter:

  extension [A](a: A)(using writer: JsonWriter[A])
    def toJson: ujson.Value = writer.write(a)

  /** The constructor `name` of a sum type, with its `fields`: an object whose
   *  only field is named after the constructor.
   */
  def constructor(name: String, fields: (String, ujson.Value)*): ujson.Value =
    ujson.Obj(name -> ujson.Obj.from(fields))

  given stringWriter: JsonWriter[String] = ujson.Str(_)
  given intWriter: JsonWriter[Int] = ujson.Num(_)
  given longWriter: JsonWriter[Long] = l => ujson.Num(l.toDouble)
  given booleanWriter: JsonWriter[Boolean] = ujson.Bool(_)

  given optionWriter[A: JsonWriter]: JsonWriter[Option[A]] = _.fold(ujson.Null)(_.toJson)
  given seqWriter[A: JsonWriter]: JsonWriter[Seq[A]] = as => ujson.Arr.from(as.map(_.toJson))
  given setWriter[A: JsonWriter]: JsonWriter[Set[A]] = as => ujson.Arr.from(as.toSeq.map(_.toJson))

  given positionWriter: JsonWriter[Position] = pos =>
    def impl(p: OffsetPosition): Seq[(String, ujson.Value)] = Seq(
      "line" -> p.line.toJson,
      "col" -> p.col.toJson,
      "point" -> p.point.toJson,
      "file" -> p.file.getAbsolutePath.toJson
    )

    pos match
      case NoPosition =>
        ujson.Obj("kind" -> constructor("Unknown"))

      case pos: OffsetPosition =>
        ujson.Obj.from(("kind" -> constructor("Offset")) +: impl(pos))

      case range: RangePosition =>
        ujson.Obj(
          "kind" -> constructor("Range"),
          "begin" -> ujson.Obj.from(impl(range.focusBegin)),
          "end" -> ujson.Obj.from(impl(range.focusEnd))
        )

  given identifierWriter: JsonWriter[Identifier] = id =>
    ujson.Obj("name" -> id.name.toJson, "gid" -> id.globalId.toJson, "id" -> id.id.toJson)
