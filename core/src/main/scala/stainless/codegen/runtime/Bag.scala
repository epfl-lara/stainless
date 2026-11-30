/* Copyright 2009-2021 EPFL, Lausanne */

package stainless.codegen.runtime

import stainless.{OrderedSet, toOrderedSet, toVectorMap, orderedGroupBy, orderedGroupMap, orderedGroupMapReduce, orderedKeySet}

import scala.collection.mutable.LinkedHashMap

import scala.collection.mutable.{Map => MutableMap}

final class Bag private(private val underlying: MutableMap[AnyRef, BigInt]) {
  def this() = this(LinkedHashMap.empty)

  // Use mutation! Useful at building time.
  def insert(key: AnyRef, count: BigInt): Unit = {
    underlying += key -> count
  }

  def getElements(): Iterable[(AnyRef, BigInt)] = underlying

  def get(key: AnyRef): BigInt = underlying.getOrElse(key, BigInt.ZERO)

  def add(key: AnyRef): Bag = {
    val nm = underlying.clone
    nm += key -> (get(key).add(BigInt.ONE))
    new Bag(nm)
  }

  def union(that: Bag): Bag =
    new Bag(LinkedHashMap.empty ++ (underlying.orderedKeySet ++ that.underlying.orderedKeySet).map {
      k => k -> (get(k).add(that.get(k)))
    })

  def intersect(that: Bag): Bag =
    new Bag(LinkedHashMap.empty ++ (underlying.orderedKeySet intersect that.underlying.orderedKeySet).map {
      key => key -> {
        val (v1, v2) = (underlying(key), that.underlying(key))
        if (v1.lessThan(v2)) v1 else v2
      }
    })

  def difference(that: Bag): Bag =
    new Bag(LinkedHashMap.empty ++ underlying.toSeq.flatMap { case (key, value) =>
      val diff = value.sub(that.get(key))
      if (diff.greaterThan(BigInt.ZERO)) Some(key -> diff) else None
    })

  override def equals(that: Any): Boolean = that match {
    case b: Bag => underlying == b.underlying
    case _ => false
  }

  override def hashCode: Int = underlying.hashCode

  override def toString: String = underlying.map(p => s"${p._1} -> ${p._2}").mkString("Bag(", ", ", ")")
}
