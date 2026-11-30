/* Copyright 2009-2022 EPFL, Lausanne */

package stainless
package collection

import stainless.annotation._
import stainless.lang._
import StaticChecks._

@library
object MutableListMap {
  def empty[K, V]: MutableListMap[K, V] = MutableListMap(ListMap.empty[K, V])
}
@library
case class MutableListMap[K, V](var underlying: ListMap[K, V]) {
  def toList: List[(K, V)] = underlying.toList
  def apply(key: K): V = {
    require(contains(key))
    underlying(key)
  }
  def get(key: K): Option[V] = underlying.get(key)
  def contains(key: K): Boolean = underlying.contains(key)
  def isEmpty: Boolean = underlying.isEmpty
  def isize: Int = {
    require(toList.size < Integer.MAX_VALUE)
    underlying.isize
  }
  def size: BigInt = {
    underlying.size
  }
  def keys(): List[K] = underlying.keys()
  def keysOf(value: V): List[K] = underlying.keysOf(value)
  def update(key: K, value: V): Unit = {
    underlying = underlying + (key, value)
  }
  def remove(key: K): Unit = {
    underlying = underlying - key
  }
  def clear(): Unit = {
    underlying = ListMap.empty[K, V]
  }
}