/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import inox.collections.*


import java.io.File
import java.io.InputStream
import java.io.OutputStream
import java.io.FileInputStream
import java.io.FileOutputStream

import scala.util.{ Success, Failure }

import inox.solvers.SolverFactory

// For Hashing
import java.security.MessageDigest
import java.util.HexFormat
import java.nio.charset.StandardCharsets

object DebugSectionCacheHit extends inox.DebugSection("cachehit")
object DebugSectionCacheMiss extends inox.DebugSection("cachemiss")

/**
 * VerificationChecker with cache for VC results.
 *
 * It keeps two caches, in two files of the cache directory:
 *  - the VCs proven valid, which are then reported as [[VCStatus.ValidFromCache]];
 *  - the VCs on which the solvers timed out or reached their resource limit, which are then
 *    reported as [[VCStatus.InconclusiveFromCache]] instead of being sent to the solvers again.
 *    When iterating on a proof, these slow VCs then fail fast if they didn't change. Other
 *    inconclusive results are not cached: an unknown result is usually fast (an unsupported
 *    feature), or comes from a solver interrupted by `--fail-early` (#2037); reaching the unroll
 *    bound is not a timeout either.
 *    Their key includes the options that decide how hard the solvers try (see
 *    [[VerificationCache.solvingOptions]]), so that raising the timeout, for instance, checks them
 *    again. `--recheck-unknown-vcs` empties this cache.
 *
 * NOTE Several instance of this trait can be created, but under the constraint that they
 *      all share the same [[inox.Context]] because the cache file is shared among all instances.
 */
trait VerificationCache extends VerificationChecker { self =>
  val program: StainlessProgram

  import context.{given, _}
  import program._
  import program.symbols.{given, _}
  import program.trees._

  import VerificationCache._
  import serializer._

  private lazy val vccache = CacheLoader.get(context, utils.Caches.getCacheFilename(context), withStatus = false, reset = false)

  private lazy val inconclusiveCache = CacheLoader.get(context, utils.Caches.getInconclusiveCacheFilename(context),
    withStatus = true, reset = context.options.findOptionOrDefault(optRecheckUnknownVCs))

  private lazy val solvingOptionsBytes: Array[Byte] = solvingOptions(context.options).getBytes(StandardCharsets.UTF_8)

  private val binaryCacheFlag = context.options.findOptionOrDefault(utils.Caches.optBinaryCache)

  override def checkVC(vc: VC, origVC: VC, sf: SolverFactory { val program: self.program.type }) =
    // A precondition satisfiability check is valid when its condition is *not* valid (see
    // VerificationChecker.checkVC), yet it is built with `satisfiability = false`, so its key would be
    // that of the validity check of the same condition, whose result is the opposite: with
    // --sat-precond, the satisfiable precondition of `def f(x: BigInt) = x / 0` made the division by
    // zero valid. These checks are therefore never cached.
    if (vc.kind == VCKind.SATPrecondCheck) super.checkVC(vc, origVC, sf)
    else checkVCWithCache(vc, origVC, sf)

  private def checkVCWithCache(vc: VC, origVC: VC, sf: SolverFactory { val program: self.program.type }) = {
    reporter.debug(s" - Checking cache: '${vc.kind}' VC for ${vc.fid} @${vc.getPos}...")(using DebugSectionVerification)

    // NOTE This algorithm is not 100% perfect: it is possible that two equivalent VCs in
    //      the same program are both computed concurrently (contains return false twice),
    //      and both added to the cache. Assuming the VC result is always the same, the
    //      second result will override the first one in the cache without creating bugs.
    //      The cache file will also contain twice the same information, but it is expected
    //      that the event is rare enough and therefore will not result in huge cache files.

    val (time, tryResult) = timers.verification.cache.runAndGetTime {
      val (canonicalSymbols, canonicalExpr) =
        utils.Canonization(program)(program.symbols, vc.condition): (Symbols, Expr)


      val serialized = serializer.serialize((vc.satisfiability, canonicalSymbols, canonicalExpr))

      val key: CacheKey = vccache.computeKey(serialized.bytes)
      // A precondition satisfiability check is built with `satisfiability = false` although it is valid
      // when its condition is not, so it is set apart from the validity check of the same condition
      val satPrecond: Byte = if (vc.kind == VCKind.SATPrecondCheck) 1 else 0
      lazy val inconclusiveKey: CacheKey =
        inconclusiveCache.computeKey(serialized.bytes ++ solvingOptionsBytes :+ satPrecond)
      reporter.debug(s"Cache key size: ${key.content.size} bytes")(using DebugSectionVerification)
      if (vccache.contains(key)) {
        reporter.debug(s"Cache hit: '${vc.kind}' VC for ${vc.fid.asString} @${vc.getPos}...")(using DebugSectionVerification)
        given DebugSectionCacheHit.type = DebugSectionCacheHit
        reporter.synchronized {
          reporter.debug("The following VC has already been verified:")
          debugVC(vc, origVC)
          reporter.debug("--------------")
        }
        VCResult(VCStatus.ValidFromCache, None, None, None)
      } else if (inconclusiveCache.contains(inconclusiveKey)) {
        val status = inconclusiveCache.status(inconclusiveKey)
        reporter.debug(s"Cache hit ($status): '${vc.kind}' VC for ${vc.fid.asString} @${vc.getPos}...")(using DebugSectionVerification)
        given DebugSectionCacheHit.type = DebugSectionCacheHit
        reporter.synchronized {
          reporter.debug(s"The following VC was already found $status (--recheck-unknown-vcs checks it again):")
          debugVC(vc, origVC)
          reporter.debug("--------------")
        }
        VCResult(VCStatus.InconclusiveFromCache(status), None, None, None)
      } else {
        reporter.synchronized {
          reporter.debug(s"Cache miss: '${vc.kind}' VC for ${vc.fid.asString} @${vc.getPos}...")
          reporter.ifDebug { debug =>
            given DebugSectionCacheMiss.type = DebugSectionCacheMiss
            given PrinterOptions = new PrinterOptions(printUniqueIds = true, printTypes = true, symbols = Some(canonicalSymbols))
            
            debugVC(vc, origVC)
            debug("Canonical symbols:")
            debug(" ## SORTS ##")
            debug(canonicalSymbols.sorts.values.map(_.asString).toList.sorted.mkString("\n\n"))
            debug(" ## FUNCTIONS ##")
            debug(canonicalSymbols.functions.values.map(_.asString).toList.sorted.mkString("\n\n"))
            debug("Canonical verification condition:")
            debug(canonicalExpr)
            debug("--------------")
          } (using DebugSectionCacheMiss)
        }

        val result = super.checkVC(vc, origVC, sf)
        if (result.isValid && vc.condition != BooleanLiteral(true)) {
          vccache `addPersistently` key
        } else if (inconclusiveStatuses.contains(result.status)) {
          inconclusiveCache.addPersistently(inconclusiveKey, result.status)
        }

        result
      }
    }

    // Update the result with the correct processing time
    tryResult match {
      case Failure(e) => reporter.internalError(e)
      case Success(result) => result.copy(time = Some(time))
    }
  }
}

object VerificationCache {
  private val serializer = utils.Serializer(stainless.trees)
  import serializer.{given, _}

  /** The statuses of the entries of the cache of inconclusive VCs, with their code in its file.
    * Earlier versions also cached unknown VCs (code 1) and the VCs that reached the unroll bound
    * (code 4): these entries of existing files are ignored.
    */
  private val inconclusiveStatusOfCode: Map[Byte, VCStatus[Nothing]] = OrderedMap(
    2.toByte -> VCStatus.Timeout,
    3.toByte -> VCStatus.ResourceLimit,
  )
  private val inconclusiveStatuses: Map[VCStatus[Any], Byte] = inconclusiveStatusOfCode.map(_.swap)
  /** The codes of the statuses that earlier versions cached, which are now skipped when loading a file. */
  private val ignoredStatusCodes: Set[Byte] = OrderedSet(1.toByte, 4.toByte)

  /** The options that decide whether the solvers can decide a VC, which the key of an inconclusive
    * VC includes: a VC that timed out is checked again with a larger timeout, or other solvers.
    */
  def solvingOptions(options: inox.Options): String = {
    import inox.solvers._
    Seq(
      "solvers" -> options.findOptionOrDefault(inox.optSelectedSolvers).toSeq.sorted.mkString(","),
      "timeout" -> options.findOptionOrDefault(inox.optTimeout).toMillis,
      "z3-rlimit" -> options.findOptionOrDefault(smtlib.optZ3Rlimit),
      "cvc5-rlimit" -> options.findOptionOrDefault(smtlib.optCVC5Rlimit),
      "unroll-bound" -> options.findOptionOrDefault(unrolling.optUnrollBound),
      "unroll-factor" -> options.findOptionOrDefault(unrolling.optUnrollFactor),
      "feeling-lucky" -> options.findOptionOrDefault(unrolling.optFeelingLucky),
      "check-models" -> options.findOptionOrDefault(optCheckModels),
      "function-equality" -> options.findOptionOrDefault(unrolling.optFunctionEquality),
    ).map((name, value) => s"$name=$value").mkString(";", ";", "")
  }

  object CacheKey{
    def apply(content: Seq[Byte]): CacheKey = CacheKey(content.toArray)
  }
  case class CacheKey(content: Array[Byte]){
    override def equals(that: Any): Boolean = that match {
      case c: CacheKey => java.util.Arrays.equals(content, c.content)
      case _ => false
    }
    override val hashCode: Int = java.util.Arrays.hashCode(content)

    def toSeq: Seq[Byte] = content.toSeq
  }

  /** Cache with the ability to save itself to disk.
    *
    * With `withStatus`, each key of the file is followed by the code of its status (see
    * [[inconclusiveStatuses]]).
    */
  private class Cache(ctx: inox.Context, cacheFile: File, withStatus: Boolean) {
    val hashingFunctionName = "SHA-256"
    val hashSize = MessageDigest.getInstance(hashingFunctionName).getDigestLength()
    val hashCache = !ctx.options.findOptionOrDefault(utils.Caches.optBinaryCache)

    // API
    def computeKey(content: Array[Byte]): CacheKey = 
      if(hashCache) {
        val bytes = MessageDigest.getInstance(hashingFunctionName).digest(content)
        CacheKey(bytes)
      } else {
        CacheKey(content)
      }
    def contains(key: CacheKey): Boolean = underlying.contains(key)
    def status(key: CacheKey): VCStatus[Nothing] = inconclusiveStatusOfCode(underlying(key))
    def +=(entry: (CacheKey, Byte)): Unit = underlying(entry._1) = entry._2
    def addPersistently(key: CacheKey): Unit = addPersistently(key, noStatus)
    def addPersistently(key: CacheKey, status: VCStatus[Any]): Unit = addPersistently(key, inconclusiveStatuses(status))

    private def addPersistently(key: CacheKey, code: Byte): Unit = {
      this += key -> code
      this.synchronized {
        CacheKeySerializer.serialize(key, out)
        if (withStatus) out.write(code.toInt)
      }
    }

    /** Removes all the entries, from memory and from the file. */
    def clear(): Unit = this.synchronized {
      underlying.clear()
      // `out` appends, so it writes at the end of the emptied file
      new FileOutputStream(cacheFile, false).close()
    }

    /** Reads the next entry of `in`, or throws an [[java.io.EOFException]] at its end. An entry
      * with a status that is no longer cached (see [[ignoredStatusCodes]]) is read as `None`.
      */
    def readEntry(in: InputStream): Option[(CacheKey, Byte)] = {
      val key = CacheKeySerializer.deserialize(in)
      if (withStatus) {
        val code = in.read()
        if (code >= 0 && ignoredStatusCodes(code.toByte)) None
        else if (code < 0 || !inconclusiveStatusOfCode.contains(code.toByte)) throw new java.io.EOFException()
        else Some(key -> code.toByte)
      } else Some(key -> noStatus)
    }

    object CacheKeySerializer {
      def serialize(key: CacheKey, out: OutputStream): Unit = {
        if(hashCache){
          assert(key.content.size == hashSize)
          out.write(key.content)
        } else {
          serializer.serialize(key.toSeq, out)
        }
      }

      def deserialize(in: InputStream): CacheKey = {
        if(hashCache){
          val bytes = new Array[Byte](hashSize)
          if (in.available() < hashSize) throw new java.io.EOFException()
          in.read(bytes)
          CacheKey(bytes)
        } else {
          CacheKey(serializer.deserialize[Seq[Byte]](in))
        }
      }
    }

    // Implementation details
    private val underlying = ConcurrentLookupMap.empty[CacheKey, Byte]
    private val noStatus: Byte = 0

    // output stream used to save verified VCs
    private val out =
      if (cacheFile.exists) new FileOutputStream(cacheFile, true)
      else new FileOutputStream(cacheFile)
  }


  /**
   * Only two tasks for the cache loader:
   *  - initialize the cache from the file,
   *  - return the same [[Cache]] instance for the same [[File]].
   */
  private object CacheLoader {

    private val db = MutableOrderedMap[File, Cache]()

    /** The run (its context) that last emptied each cache: a cache is emptied once per run, as
      * several checkers of a run load it, and a process can do several runs (`--watch`, tests).
      */
    private val resetBy = MutableOrderedMap[File, java.lang.ref.WeakReference[inox.Context]]()

    /**
     * Opens an ObjectInputStream and catches corruption errors
     */
    private def openStream(ctx: inox.Context, file: File): InputStream = {
      try new FileInputStream(file)
      catch {
        case e: java.io.FileNotFoundException =>
          ctx.reporter.fatalError(s"Could not open cache file at $file.")
      }
    }

    /**
     * Closes an ObjectInputStream and catches potential IO errors
     */
    private def closeStream(ctx: inox.Context, in: InputStream, file: File) = {
      try in.close()
      catch {
        case e: java.io.IOException =>
          ctx.reporter.error(s"Could not close InputStream of $file properly.")
      }
    }



    /**
     * Create a cache with the data stored in the given file if it exists.
     *
     * NOTE This function assumes the file is not written by another process
     *      while being loaded!
     */
    def get(ctx: inox.Context, filename: String, withStatus: Boolean, reset: Boolean): Cache = this.synchronized {
      val cacheFile: File = utils.Caches.getCacheFile(ctx, filename)

      val alreadyReset = resetBy.get(cacheFile).exists(_.get eq ctx)
      if (reset && !alreadyReset) {
        resetBy(cacheFile) = new java.lang.ref.WeakReference(ctx)
        db.get(cacheFile) match {
          case Some(cache) => cache.clear()
          case None =>
            if (cacheFile.exists && !cacheFile.delete())
              ctx.reporter.fatalError(s"Could not delete the cache file $cacheFile.")
        }
      }

      db.getOrElse(cacheFile, {
        val cache = new Cache(ctx, cacheFile, withStatus)

        if (cacheFile.exists) {
          val in = openStream(ctx, cacheFile)

          try {
            while (true) {
              cache.readEntry(in).foreach(cache += _)
            }
          } catch {
            case e: java.io.EOFException => // Silently consume expected exception.
          } finally {
            closeStream(ctx, in, cacheFile)
          }
        }

        db(cacheFile) = cache
        cache
      })
    }
  }
}

