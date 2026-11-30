/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import java.io.File

/** A wrapper around a byte array that provides valid equality and hashCode functions.
  * This class is useful for implementing caches based on efficient binary representations
  * of the cache keys. */
class Bytes(val bytes: Array[Byte]) {
  override def equals(that: Any): Boolean = that match {
    case b: Bytes => java.util.Arrays.equals(bytes, b.bytes)
    case _ => false
  }

  override val hashCode: Int = java.util.Arrays.hashCode(bytes)
}

object Bytes {
  def apply(bytes: Array[Byte]) = new Bytes(bytes)
}

object Caches {

  /** Caches used by stainless' components are stored in the same directory, denoted by this option. */
  object optCacheDir extends FileOptionDef {
    val name = "cache-dir"
    val default = new File(".stainless-cache/")
    override val usageRhs = "DIR"
  }

  object optBinaryCache extends inox.FlagOptionDef("binary-cache", false)

  /**
    * Return the filename for the cache file, depending on the type of cache (Hash or Binary).
    */
  def getCacheFilename(ctx: inox.Context): String = 
    if (ctx.options.findOptionOrDefault(optBinaryCache)) "vccachebin.bin" else "vccachehash.bin" 

  /**
    * Return the filename for the cache of the VCs that the solvers could not decide.
    */
  def getInconclusiveCacheFilename(ctx: inox.Context): String =
    if (ctx.options.findOptionOrDefault(optBinaryCache)) "vccachebin-unknown.bin" else "vccachehash-unknown.bin"

  /**
   * Get the cache file after creating the cache directory.
   *
   * The cache file itself is not created. Return None when the switch if off.
   */
  def getCacheFile(ctx: inox.Context, optCacheSwitch: inox.FlagOptionDef, filename: String): Option[File] = {
    val cacheEnabled = ctx.options `findOptionOrDefault` optCacheSwitch
    if (cacheEnabled) Some(getCacheFile(ctx, filename)) else None
  }

  /**
   * Get the cache file after creating the cache directory and its subdirectory [[subdir]].
   *
   * The cache file itself is not created. Return None when the switch if off.
   */
  def getCacheFile(ctx: inox.Context, optCacheSwitch: inox.FlagOptionDef, subdir: String, filename: String): Option[File] =
    getCacheFile(ctx, optCacheSwitch, subdir) map { getSubFile(_, filename) }

  /**
   * Get the cache file after creating the cache directory.
   *
   * The cache file itself is not created.
   */
  def getCacheFile(ctx: inox.Context, filename: String): File = {
    val cacheDir = ctx.options.findOptionOrDefault(optCacheDir).getAbsoluteFile
    getSubFile(cacheDir, filename)
  }

  private def getSubFile(dir: File, filename: String): File = {
    dir.mkdirs()
    assert(dir.isDirectory, s"Not a directory: ${dir.getAbsolutePath}")
    new File(dir, filename)
  }
}

