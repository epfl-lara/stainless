/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package verification

import org.scalatest.funspec.AnyFunSpec

import java.nio.file.Files
import scala.concurrent.Await
import scala.concurrent.duration.Duration

import extraction.ExtractionSummary

class VerificationCacheSuite extends AnyFunSpec with InputUtils {

  // The precondition of `divByZero` (none) is satisfiable, and its division by zero is invalid: both
  // conditions are `false`.
  val source =
    """|object Test {
       |  def divByZero(x: BigInt): Boolean = x / BigInt(0) == BigInt(10)
       |}""".stripMargin

  /** The results of the VCs of `source`, verified with `options` and the VC cache of `cacheDir`. */
  def verify(cacheDir: java.io.File, options: inox.OptionValue[?]*): Map[VCKind, VCResult[?]] = {
    val ctx: inox.Context = stainless.TestContext(inox.Options(Seq(
      inox.optSelectedSolvers(Set("smt-z3")),
      optVCCache(true),
      utils.Caches.optCacheDir(cacheDir),
    ) ++ options))
    import ctx.given
    val (_, xlangProgram) = load(List(source))
    val run = VerificationComponent.run(extraction.pipeline)
    val (symbols, _) = run.extract(xlangProgram.symbols)
    val funs = symbols.functions.values.filter(_.id.name == "divByZero").map(_.id).toSeq
    val analysis = Await.result(run.execute(funs, symbols, ExtractionSummary.NoSummary), Duration.Inf)
    analysis.vrs.map((vc, result) => vc.kind -> result).toMap
  }

  describe("the VC cache") {
    it("does not take a satisfiable precondition for a valid VC") {
      val cacheDir = Files.createTempDirectory("stainless-vc-cache").toFile
      val withSatPrecond = verify(cacheDir, optSatPrecond(SatPrecondMode.All))
      assert(withSatPrecond(VCKind.SATPrecondCheck).status == VCStatus.Valid)
      assert(withSatPrecond(VCKind.DivisionByZero).isInvalid)
      // Also in another run, which reads the cache written by the first one
      assert(verify(cacheDir)(VCKind.DivisionByZero).isInvalid)
    }
  }
}
