/* Copyright 2009-2021 EPFL, Lausanne */

package stainless

import inox.{ DebugSection, Options, OptionValue }
import stainless.verification.optVCCache

import java.io.File

object TestContext {

  /** The directory of the VC cache that the tests share, given by the system property `vc-cache-dir`.
   *
   * The CI sets it to reuse the VCs proven valid by the nightly run (see `stainless-tests.yml`).
   * It is ignored in the runs that record what the benchmarks need of the solvers (the system
   * properties `calibrate` and `resource-usage`), as a VC found in the cache costs nothing.
   */
  val vcCacheDir: Option[File] = {
    def set(property: String) = sys.props.get(property).exists(_.nonEmpty)
    sys.props.get("vc-cache-dir").filter(_.nonEmpty)
      .filterNot(_ => set("calibrate") || set("resource-usage"))
      .map(new File(_).getAbsoluteFile)
  }

  /**
   * Create a context for testing purposes.
   *
   * Unless explicitely present in [[options]], the returned context uses the VC cache of
   * [[vcCacheDir]] when it is set, and no VC cache otherwise.
   */
  def apply(options: Options): inox.Context = {
    val newOptions =
      if ((options.findOption(optVCCache)).isDefined) options
      else vcCacheDir match {
        case Some(dir) => options + OptionValue(optVCCache)(true) + OptionValue(utils.Caches.optCacheDir)(dir)
        case None => options + OptionValue(optVCCache)(false)
      }
    inox.TestContext(newOptions)
  }

  /**
   * Use for debug purposes.
   *
   * The returned context has a DefaultReporter.
   **/
  def debug(sections: Set[DebugSection] = Set.empty, options: Options = Options.empty): inox.Context = {
    val reporter = new stainless.DefaultReporter(sections)
    val ctx = apply(options)
    inox.Context(reporter, ctx.interruptManager, ctx.options, ctx.timers)
  }

  def empty: inox.Context = apply(Options.empty)

}


