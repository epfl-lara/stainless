package stainless
package frontends.dotc

import inox.collections.*

import dotty.tools.dotc
import dotc._
import core._
import Decorators.toMessage
import dotc.util._
import Contexts.{Context => DottyContext}
import plugins._
import Phases._
import Symbols._
import transform._
import reporting._
import inox.{Context, DebugSection, utils => InoxPosition}
import stainless.frontend
import stainless.frontend.{CallBack, Frontend}
import Utils._

object StainlessPlugin {
  val PluginName                       = "stainless"
  val PluginDescription                = "Inject Stainless verification pipeline"
  val EnableVerificationOptionName     = "verify:"
  val EnableGhostEliminationOptionName = "ghost-elim:"
  val TimeoutOptionName                = "timeout:"
  val FunctionsOptionName              = "functions:"
  val ConfigurationFileName            = "config-file:"

  /** The language features that programs using the Stainless library need: the library is compiled
   *  with qualified types, which marks all its definitions as experimental. */
  val RequiredLanguageFeatures = Seq("experimental.qualifiedTypes", "experimental.qualifiedTypes.silent")

  /** Enables the compiler settings that Stainless needs, so that users don't have to pass them:
   *  -Yretain-trees and the language features of qualified types.
   *
   *  It is called from the `initContext` of the phases of the plugin, which receives the context
   *  the compiler then runs all the phases with: the settings it changes apply to the whole run.
   *  Settings read before that point keep the value of the command line. In particular, the
   *  phases that are disabled by a setting are already dropped from the phase plan, so
   *  -Yqualified-types-anf can't be enabled this way: programs that need it must pass it.
   */
  def enableRequiredSettings(ctx: Contexts.FreshContext): Unit = {
    given DottyContext = ctx
    val settings = ctx.settings
    // Stainless extracts the definitions of binary dependencies (such as the Stainless library)
    // from the trees of their Tasty files, which the compiler keeps only with -Yretain-trees.
    if (!settings.YretainTrees.value)
      ctx.setSetting(settings.YretainTrees, true)
    // The values of -language are compared to strings by `Feature.enabledBySetting`
    val enabled = settings.language.value.asInstanceOf[List[Any]]
    val missing = RequiredLanguageFeatures.filterNot(feature => enabled.exists(_ == feature))
    if (missing.nonEmpty)
      ctx.setSetting(settings.language, (enabled ++ missing).asInstanceOf[List[config.Settings.Setting.ChoiceWithHelp[String]]])
  }
}

case class PluginOptions(
  enableVerification: Boolean,
  enableGhostElimination: Boolean,
  timeout: Option[Double],
  functions: Seq[String],
  configFile: Option[stainless.OptionOrDefault[java.io.File]],
)

class StainlessPlugin extends StandardPlugin {
  import StainlessPlugin._

  override val name: String = PluginName
  override val description: String = PluginDescription

  override def initialize(options: List[String])(using DottyContext): List[PluginPhase] = {
    val pluginOpts = parseOptions(options)
    List(
      if (pluginOpts.enableVerification)
        Some(new ExtractionAndVerification(pluginOpts.timeout, pluginOpts.functions, pluginOpts.configFile))
      else None,
      if (pluginOpts.enableGhostElimination)
        Some(new GhostAccessRewriter(if (pluginOpts.enableVerification) "stainless" else Pickler.name))
      else None
    ).flatten
  }

//  def init(options: List[String]): List[PluginPhase] = {
//    val pluginOpts = parseOptions(options)
//    List(
//      if (pluginOpts.enableVerification)
//        Some(new ExtractionAndVerification)
//      else None,
//      if (pluginOpts.enableGhostElimination)
//        Some(new GhostAccessRewriter(if (pluginOpts.enableVerification) "stainless" else Pickler.name))
//      else None
//    ).flatten
//  }

  private def parseOptions(options: List[String]): PluginOptions = {
    var enableVerification = true
    var enableGhostElimination = true
    var timeout: Option[Double] = None
    var functions: Seq[String] = Seq.empty
    var configFile: Option[stainless.OptionOrDefault[java.io.File]] = None

    for (option <- options) {
      if (option.startsWith(EnableVerificationOptionName)) {
        val value = option.substring(EnableVerificationOptionName.length)
        parseBoolean(value) foreach { value =>
          enableVerification = value
        }
      }
      else if (option.startsWith(EnableGhostEliminationOptionName)) {
        val value = option.substring(EnableGhostEliminationOptionName.length)
        parseBoolean(value) foreach { value =>
          enableGhostElimination = value
        }
      }
      else if (option.startsWith(TimeoutOptionName)) {
        val value = option.substring(TimeoutOptionName.length)
        value.toDoubleOption.foreach { seconds =>
          if (seconds >= 0.0 && !seconds.isInfinity && !seconds.isNaN)
            timeout = Some(seconds)}
      }
      else if (option.startsWith(FunctionsOptionName)) {
        val value = option.substring(FunctionsOptionName.length)
        parseFunctions(value).foreach { names =>
          functions = names
        }
      }
      else if (option.startsWith(ConfigurationFileName)) {
        val value = option.substring(ConfigurationFileName.length)
        // val parsed = stainless.optConfigFile.parser(value).getOrElse {
        //   throw new IllegalArgumentException(s"Invalid value for plugin option 'config-file': $value")
        // }
        configFile = stainless.optConfigFile.parser(value) //Some(parsed)
      }
    }
    PluginOptions(
      enableVerification = enableVerification,
      enableGhostElimination = enableGhostElimination,
      timeout = timeout,
      functions = functions,
      configFile = configFile
      )
  }

  private def parseBoolean(str: String): Option[Boolean] =
    str match {
      case "false" | "no" => Some(false)
      case "true" | "yes" => Some(true)
      case _ => None
    }

  private def parseFunctions(str: String): Option[Seq[String]] =
    // options argument of initialize would split ',' separated string as other -P:stainless: options
    val value = str.split(";", -1).toSeq.map(_.trim).filter(_.nonEmpty).mkString(",")
    stainless.optFunctions.parser(value)

  private class ExtractionAndVerification(
    timeout: Option[Double],
    functions: Seq[String],
    configFile: Option[stainless.OptionOrDefault[java.io.File]],
  ) extends PluginPhase {
    override val phaseName = "stainless"
    override val runsAfter = OrderedSet(Pickler.name)
    override val runsBefore = OrderedSet(FirstTransform.name)

    override def initContext(ctx: Contexts.FreshContext): Unit = enableRequiredSettings(ctx)

    private var extraction: Option[StainlessExtraction] = None
    private var callback: Option[CallBack] = None
    private var exportedSymsMapping: ExportedSymbolsMapping = ExportedSymbolsMapping.empty

    // This method id called for every compilation unit, and in the same thread.
    // It is called within super.runOn.
    override def run(using DottyContext): Unit =
      extraction.get.extractUnit(exportedSymsMapping).foreach(extracted =>
        callback.get(extracted.file, extracted.unit, extracted.classes, extracted.functions, extracted.typeDefs))

    override def runOn(units: List[CompilationUnit])(using dottyCtx: DottyContext): List[CompilationUnit] = {
      val mainHelper = new stainless.MainHelpers {
        override val factory = new frontend.FrontendFactory{
          override def apply(ctx: Context, compilerArgs: Seq[String], callback: CallBack): Frontend =
            sys.error("stainless.MainHelpers#factory should never be called from the dotty plugin")
          override protected val libraryPaths: Seq[String] = Seq.empty
        }
      }
      val inoxCtx = {
        // --config-file:FILE
        val configFileOptions = configFile.toSeq.map(stainless.optConfigFile(_))
        val base = mainHelper.getConfigContext(inox.Options(configFileOptions))(using new stainless.PlainTextReporter(Set.empty))
        val adapter = new ReporterAdapter(base.reporter.debugSections)
        // --timeout:t
        val timeoutOptions = timeout.toSeq.map(inox.optTimeout(_))
        // --function:f1;f2;...
        val functionOptions = functions.headOption.toSeq.map(_ => stainless.optFunctions(functions))
        
        inox.Context(
          reporter         = adapter,
          interruptManager = new inox.utils.InterruptManager(adapter),
          options          = base.options ++ timeoutOptions ++ functionOptions,
          timers           = base.timers,
        )
      }
      val cb = stainless.frontend.getCallBack(using inoxCtx)
      // Not pretty at all... Oh well...
      callback = Some(cb)
      extraction = Some(new StainlessExtraction(inoxCtx))
      exportedSymsMapping = Utils.exportedSymbolsMapping(inoxCtx, this.start, units)

      cb.beginExtractions()
      val unitRes = super.runOn(units)
      // The definitions of binary dependencies (e.g. the Stainless library, when it is on the
      // classpath rather than compiled along with the project) are extracted from their Tasty files.
      // The trees of these files are only available with -Yretain-trees, which `initContext` enables.
      extraction.get.extractTastyUnits(exportedSymsMapping, inoxCtx).foreach(extracted =>
        cb(extracted.file, extracted.unit, extracted.classes, extracted.functions, extracted.typeDefs))
      cb.endExtractions()
      cb.join()

      val report = cb.getReport
      report foreach { report =>
        report.emit(inoxCtx)
      }

      unitRes
    }
  }

  class ReporterAdapter(debugSections: Set[DebugSection])(using dottyCtx: DottyContext) extends inox.PlainTextReporter(debugSections) {
    import dotty.tools.io._
    import Diagnostic._
    import Message._

    private def toSourceFile(file: java.io.File): SourceFile =
      dottyCtx.getSource(AbstractFile.getFile(file.getPath), scala.io.Codec.UTF8)

    private def toDottyPos(pos: InoxPosition.Position): SourcePosition = pos match {
      case InoxPosition.NoPosition =>
        NoSourcePosition

      case InoxPosition.OffsetPosition(_, _, point, file) =>
        SourcePosition(toSourceFile(file), Spans.Span(point, point, point))

      case InoxPosition.RangePosition(_, _, pointFrom, _, _, pointTo, file) =>
        SourcePosition(toSourceFile(file), Spans.Span(pointFrom, pointFrom, pointTo))
    }

    override def clearProgress(): Unit = ()

    override def doEmit(message: Message): Unit = {
      val pos = toDottyPos(message.position)

      message.msg match {
        case msg: ReportMessage =>
          msg.emit(this)

        case msg: String =>
          message.severity match {
            case INFO                     => dottyCtx.reporter.report(Info(msg, pos))
            case WARNING                  => dottyCtx.reporter.report(Warning(msg.toMessage, pos))
            case ERROR | FATAL | INTERNAL => dottyCtx.reporter.report(Diagnostic.Error(msg, pos))
            case _                        => dottyCtx.reporter.report(Info(msg, pos)) // DEBUG messages are at reported at INFO level
          }

        case _ => ()
      }
    }
  }
}
