/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package verification

import org.scalatest.funspec.AnyFunSpec

import java.io.File
import java.nio.file.Files
import scala.concurrent.Await
import scala.concurrent.duration.Duration

import extraction.ExtractionSummary
import inox.solvers.smtlib.optZ3Rlimit

class InconclusiveVCCacheSuite extends AnyFunSpec with InputUtils {

  // z3 cannot prove `fermat3` within a resource limit of 1 million units, which is deterministic,
  // unlike a timeout. `ok` is valid and `wrong` invalid. `size` needs induction: with a small unroll
  // bound, it reaches that bound.
  val source =
    """|import stainless.lang._
       |object Test {
       |  def fermat3(x: BigInt, y: BigInt, z: BigInt): Unit = {
       |    require(x > 0 && y > 0 && z > 0)
       |  }.ensuring(_ => x*x*x + y*y*y != z*z*z)
       |
       |  def ok(x: BigInt): BigInt = {
       |    x + 1
       |  }.ensuring(_ > x)
       |
       |  def wrong(x: BigInt): BigInt = {
       |    x - 1
       |  }.ensuring(_ > x)
       |
       |  def count(n: BigInt): BigInt = if (n <= 0) BigInt(0) else count(n - 1) + 1
       |
       |  def size(n: BigInt): Unit = {
       |    ()
       |  }.ensuring(_ => count(n) >= 0)
       |}""".stripMargin

  /** The status of the postcondition of `fermat3`, `ok` and `wrong`, verified with `options` and the
    * VC caches of `cacheDir`.
    */
  def verify(cacheDir: File, options: inox.OptionValue[?]*): Map[String, VCStatus[?]] =
    verifyFunctions(Set("fermat3", "ok", "wrong"), cacheDir, options*)

  def verifyFunctions(names: Set[String], cacheDir: File, options: inox.OptionValue[?]*): Map[String, VCStatus[?]] = {
    // The first value of an option wins, so `options` come first
    val ctx: inox.Context = stainless.TestContext(inox.Options(options ++ Seq(
      inox.optSelectedSolvers(Set("smt-z3")),
      optZ3Rlimit(1),
      optVCCache(true),
      utils.Caches.optCacheDir(cacheDir),
    )))
    import ctx.given
    val (_, xlangProgram) = load(List(source))
    val run = VerificationComponent.run(extraction.pipeline)
    val (symbols, _) = run.extract(xlangProgram.symbols)
    val funs = symbols.functions.values.filter(fd => names(fd.id.name)).map(_.id).toSeq
    val analysis = Await.result(run.execute(funs, symbols, ExtractionSummary.NoSummary), Duration.Inf)
    analysis.vrs.collect { case (vc, result) if vc.kind == VCKind.Postcondition => vc.fid.name -> result.status }.toMap
  }

  val fromCache = VCStatus.InconclusiveFromCache(VCStatus.ResourceLimit)

  describe("the cache of inconclusive VCs") {
    it("reports a VC found inconclusive by an earlier run without checking it again") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      val first = verify(cacheDir)
      assert(first("fermat3") == VCStatus.ResourceLimit)
      assert(first("ok") == VCStatus.Valid)
      assert(first("wrong").isInstanceOf[VCStatus.Invalid[?]])

      val second = verify(cacheDir)
      assert(second("fermat3") == fromCache)
      assert(second("ok") == VCStatus.ValidFromCache)
      // Invalid VCs are never cached
      assert(second("wrong").isInstanceOf[VCStatus.Invalid[?]])
      assert(new File(cacheDir, "vccachehash-unknown.bin").length == 33, "one hash and its status")
    }

    it("checks the VC again with other solving options") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      assert(verify(cacheDir)("fermat3") == VCStatus.ResourceLimit)
      assert(verify(cacheDir, optZ3Rlimit(2))("fermat3") == VCStatus.ResourceLimit)
      assert(verify(cacheDir, optZ3Rlimit(2))("fermat3") == fromCache)
    }

    it("does not cache the VCs that reach the unroll bound") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      val bound = inox.solvers.unrolling.optUnrollBound(1)
      assert(verifyFunctions(Set("size"), cacheDir, bound)("size") == VCStatus.UnrollBound)
      assert(verifyFunctions(Set("size"), cacheDir, bound)("size") == VCStatus.UnrollBound)
      assert(new File(cacheDir, "vccachehash-unknown.bin").length == 0)
    }

    // Earlier versions also cached unknown VCs (code 1) and the VCs that reached the unroll bound (code 4)
    for ((code, status) <- Seq(1 -> "unknown", 4 -> "unroll bound reached")) {
      it(s"ignores the entries of earlier versions for the VCs found $status") {
        val first = Files.createTempDirectory("stainless-vc-cache").toFile
        assert(verify(first)("fermat3") == VCStatus.ResourceLimit)
        // The entry of `fermat3`, with the status `code` after its hash, in a new directory: a process
        // loads each cache file once
        val bytes = Files.readAllBytes(new File(first, "vccachehash-unknown.bin").toPath)
        assert(bytes.length == 33)
        bytes(32) = code.toByte
        val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
        Files.write(new File(cacheDir, "vccachehash-unknown.bin").toPath, bytes)
        assert(verify(cacheDir)("fermat3") == VCStatus.ResourceLimit)
        assert(verify(cacheDir)("fermat3") == fromCache)
      }
    }

    it("is emptied by --recheck-unknown-vcs") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      assert(verify(cacheDir)("fermat3") == VCStatus.ResourceLimit)
      assert(verify(cacheDir, optRecheckUnknownVCs(true))("fermat3") == VCStatus.ResourceLimit)
      // The run that emptied the cache filled it again
      assert(verify(cacheDir)("fermat3") == fromCache)
    }
  }
}
