/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import java.io.File
import java.nio.file.Files

object JsonUtils {

  def parseFile(file: File): ujson.Value = ujson.read(file.toPath)

  def writeFile(file: File, json: ujson.Value): Unit =
    Files.writeString(file.toPath, ujson.write(json))

}
