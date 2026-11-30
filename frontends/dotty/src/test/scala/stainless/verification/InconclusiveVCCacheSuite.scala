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
  // unlike a timeout. `ok` is valid and `wrong` invalid.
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
       |}""".stripMargin

  /** The status of the postcondition of each function of `source`, verified with `options` and the
    * VC caches of `cacheDir`.
    */
  def verify(cacheDir: File, options: inox.OptionValue[?]*): Map[String, VCStatus[?]] = {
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
    val names = Set("fermat3", "ok", "wrong")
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

    it("is emptied by --recheck-unknown-vcs") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      assert(verify(cacheDir)("fermat3") == VCStatus.ResourceLimit)
      assert(verify(cacheDir, optRecheckUnknownVCs(true))("fermat3") == VCStatus.ResourceLimit)
      // The run that emptied the cache filled it again
      assert(verify(cacheDir)("fermat3") == fromCache)
    }
  }
}
