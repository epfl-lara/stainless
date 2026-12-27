/* Copyright 2009-2021 EPFL, Lausanne */

package stainless.codegen.runtime

import java.util.{LinkedHashMap => JLinkedHashMap}
import scala.jdk.CollectionConverters.*

final class Bag private(private val underlying: JLinkedHashMap[AnyRef, BigInt]) {
  def this() = this(new JLinkedHashMap[AnyRef, BigInt]())

  // Use mutation! Useful at building time.
  def insert(key: AnyRef, count: BigInt): Unit = {
    underlying.put(key, count)
  }

  def getElements(): Iterable[(AnyRef, BigInt)] = underlying.asScala

  def get(key: AnyRef): BigInt = {
    val v = underlying.get(key)
    if (v == null) BigInt.ZERO else v
  }

  def add(key: AnyRef): Bag = {
    val nm = new JLinkedHashMap(underlying)
    nm.put(key, get(key).add(BigInt.ONE))
    new Bag(nm)
  }

  def union(that: Bag): Bag = {
    val nm = new JLinkedHashMap[AnyRef, BigInt](underlying)
    val it = that.underlying.entrySet.iterator
    while (it.hasNext) {
      val entry = it.next()
      val k = entry.getKey
      nm.put(k, get(k).add(entry.getValue))
    }
    new Bag(nm)
  }

  def intersect(that: Bag): Bag = {
    val nm = new JLinkedHashMap[AnyRef, BigInt]()
    val it = underlying.entrySet.iterator
    while (it.hasNext) {
      val entry = it.next()
      val k = entry.getKey
      if (that.underlying.containsKey(k)) {
        val v1 = entry.getValue
        val v2 = that.underlying.get(k)
        nm.put(k, if (v1.lessThan(v2)) v1 else v2)
      }
    }
    new Bag(nm)
  }

  def difference(that: Bag): Bag = {
    val nm = new JLinkedHashMap[AnyRef, BigInt]()
    val it = underlying.entrySet.iterator
    while (it.hasNext) {
      val entry = it.next()
      val diff = entry.getValue.sub(that.get(entry.getKey))
      if (diff.greaterThan(BigInt.ZERO)) nm.put(entry.getKey, diff)
    }
    new Bag(nm)
  }

  override def equals(that: Any): Boolean = that match {
    case b: Bag => underlying.equals(b.underlying)
    case _ => false
  }

  override def hashCode: Int = underlying.hashCode

  override def toString: String = underlying.asScala.map(p => s"${p._1} -> ${p._2}").mkString("Bag(", ", ", ")")
}
