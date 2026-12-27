/* Copyright 2009-2021 EPFL, Lausanne */

package stainless.codegen.runtime

import java.util.{LinkedHashSet => JLinkedHashSet}
import scala.jdk.CollectionConverters.*

final class Set private(private val underlying: JLinkedHashSet[AnyRef]) {
  def this() = this(new JLinkedHashSet[AnyRef]())
  def this(elements: Array[AnyRef]) = {
    this(new JLinkedHashSet[AnyRef]())
    var i = 0
    while (i < elements.length) {
      underlying.add(elements(i))
      i += 1
    }
  }

  // Uses mutation! Useful at building time.
  def insert(elem: AnyRef): Unit = underlying.add(elem)

  def getElements: Iterable[AnyRef] = underlying.asScala

  def contains(elem: AnyRef): Boolean = underlying.contains(elem)

  def add(elem: AnyRef): Set = {
    val ns = new Set(new JLinkedHashSet(underlying))
    ns.insert(elem)
    ns
  }

  def subsetOf(that: Set): Boolean = that.underlying.containsAll(underlying)

  def union(that: Set): Set = {
    val ns = new JLinkedHashSet(underlying)
    ns.addAll(that.underlying)
    new Set(ns)
  }

  def intersect(that: Set): Set = {
    val ns = new JLinkedHashSet(underlying)
    ns.retainAll(that.underlying)
    new Set(ns)
  }

  def difference(that: Set): Set = {
    val ns = new JLinkedHashSet(underlying)
    ns.removeAll(that.underlying)
    new Set(ns)
  }

  override def equals(that: Any): Boolean = that match {
    case s: Set => underlying.equals(s.underlying)
    case _ => false
  }

  override def hashCode: Int = underlying.hashCode

  override def toString: String = underlying.asScala.mkString("Set(", ", ", ")")
}
