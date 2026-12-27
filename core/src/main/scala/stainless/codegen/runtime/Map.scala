/* Copyright 2009-2021 EPFL, Lausanne */

package stainless.codegen.runtime

import java.util.{LinkedHashMap => JLinkedHashMap, Objects}
import scala.jdk.CollectionConverters.*

final class Map(private val underlying: JLinkedHashMap[AnyRef, AnyRef], val default: AnyRef, val keyCount: Int) {
  def this(default: AnyRef, keyCount: Int) = this(new JLinkedHashMap[AnyRef, AnyRef](), default, keyCount)
  def this(default: AnyRef) = this(new JLinkedHashMap[AnyRef, AnyRef](), default, -1)

  // Uses mutation! Useful at building time.
  def insert(key: AnyRef, value: AnyRef): Unit = underlying.put(key, value)

  def getElements: Iterable[(AnyRef, AnyRef)] = underlying.asScala

  def get(key: AnyRef): AnyRef =
    if (underlying.containsKey(key)) underlying.get(key) else default

  def updated(key: AnyRef, value: AnyRef): Map = {
    val nm = new Map(new JLinkedHashMap(underlying), default, keyCount)
    nm.insert(key, value)
    nm
  }

  override def equals(that: Any): Boolean = that match {
    case m: Map =>
      var uniqueKeys = underlying.size
      var allMatch = true
      val it1 = underlying.entrySet.iterator
      while (allMatch && it1.hasNext) {
        val entry = it1.next()
        if (!Objects.equals(entry.getValue, m.get(entry.getKey))) allMatch = false
      }
      if (allMatch) {
        val it2 = m.underlying.entrySet.iterator
        while (allMatch && it2.hasNext) {
          val entry = it2.next()
          if (!underlying.containsKey(entry.getKey)) {
            uniqueKeys += 1
            if (!Objects.equals(default, entry.getValue)) allMatch = false
          }
        }
      }
      allMatch && ((keyCount >= 0 && keyCount == m.keyCount && uniqueKeys == keyCount) || Objects.equals(default, m.default))
    case _ => false
  }

  override def hashCode: Int =
    if (keyCount >= 0) keyCount
    else {
      var acc = Objects.hashCode(default)
      val it = underlying.entrySet.iterator
      while (it.hasNext) {
        val entry = it.next()
        if (!Objects.equals(entry.getValue, default)) {
          acc ^= (Objects.hashCode(entry.getKey) * 31 + Objects.hashCode(entry.getValue))
        }
      }
      acc
    }

  override def toString: String = underlying.asScala.mkString("Map(", ", ", "* -> " + default + ")")
}
