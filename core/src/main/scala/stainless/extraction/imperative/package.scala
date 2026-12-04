/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction

package object imperative {

  object optFullImperative extends inox.FlagOptionDef("full-imperative", false)

  object optOldAliasing extends inox.FlagOptionDef("old-aliasing", false)

  object trees extends imperative.Trees with oo.ClassSymbols {
    case class Symbols(
      functions: Map[Identifier, FunDef],
      sorts: Map[Identifier, ADTSort],
      classes: Map[Identifier, ClassDef],
      typeDefs: Map[Identifier, TypeDef],
    ) extends ClassSymbols with ImperativeAbstractSymbols {
      override val symbols: this.type = this
    }

    override def mkSymbols(
      functions: Map[Identifier, FunDef],
      sorts: Map[Identifier, ADTSort],
      classes: Map[Identifier, ClassDef],
      typeDefs: Map[Identifier, TypeDef],
    ): Symbols = {
      Symbols(functions, sorts, classes, typeDefs)
    }

    object printer extends Printer { val trees: imperative.trees.type = imperative.trees }
  }

  class ImperativeEliminationException(tree: inox.ast.Trees#Tree, msg: String)
    extends MalformedStainlessCode(tree, msg)

  object ImperativeEliminationException {
    def apply(tree: inox.ast.Trees#Tree, msg: String) = new ImperativeEliminationException(tree, msg)
  }

  /** A program that the aliasing rewrite rejects, at `tree`: `headline`, then each line of `facts`, indented. */
  class AliasingRewriteException(tree: inox.ast.Trees#Tree, headline: String, facts: Seq[String] = Seq.empty)
    extends MalformedStainlessCode(tree, if (facts.isEmpty) headline else (s"$headline:" +: facts).mkString("\n  "))

  extension (tree: inox.ast.Trees#Tree) {
    /** The first line of `tree`, cut to `length` characters. */
    def asShortString(length: Int): String = {
      val line = tree.toString.linesIterator.nextOption().getOrElse("")

      if (line.length <= length) line else line.take(length - 1) + "…"
    }
  }

  /**
    * This pipeline enforces non-aliasing of mutable state
    */
  def oldImperative(using inox.Context) = {
    utils.NamedPipeline("SameAsLowering", SameAsLowering(trees)).andThen(
    utils.NamedPipeline("EffectElaboration", EffectElaboration(trees)).andThen(  // only drops definitions
    utils.NamedPipeline("AntiAliasing", AntiAliasing(trees)).andThen(
    utils.NamedPipeline("ReturnElimination", ReturnElimination(trees)).andThen(
    utils.NamedPipeline("ImperativeCodeElimination", ImperativeCodeElimination(trees)).andThen(
    utils.NamedPipeline("ImperativeCleanup", ImperativeCleanup(trees, oo.trees)))))))
  }

  /**
    * This pipeline uses dynamic frames to handle shared mutable state
    *
    * "Generalized Arrays for Stainless Frames" VMCAI 2022
    * https://link.springer.com/chapter/10.1007/978-3-030-94583-1_17
    */
  def fullImperative(using inox.Context) = {
    utils.NamedPipeline("SameAsLowering", SameAsLowering(trees)).andThen(
    utils.NamedPipeline("EffectElaboration", EffectElaboration(trees)).andThen(
    utils.NamedPipeline("ImperativeCodeElimination", ImperativeCodeElimination(trees)).andThen(
    utils.NamedPipeline("ImperativeCleanup", ImperativeCleanup(trees, oo.trees)))))
  }

  /**
    * This pipeline tracks aliasing with a heap approximation, and refreshes every alias of a mutated object
    */
  def defaultImperative(using inox.Context) = {
    utils.NamedPipeline("SameAsLowering", SameAsLowering(trees)).andThen(
    utils.NamedPipeline("EffectElaboration", EffectElaboration(trees)).andThen(
    utils.NamedPipeline("EffectsCheck", EffectsCheck(trees)).andThen(
    utils.NamedPipeline("FunctionRewrite", FunctionRewrite(trees)).andThen(
    utils.NamedPipeline("OperandHoisting", OperandHoisting(trees)).andThen(
    utils.NamedPipeline("AssignmentRewrite", AssignmentRewrite(trees)).andThen(
    utils.NamedPipeline("ReturnElimination", ReturnElimination(trees)).andThen(
    utils.NamedPipeline("ImperativeCodeElimination", ImperativeCodeElimination(trees)).andThen(
    utils.NamedPipeline("ImperativeCleanup", ImperativeCleanup(trees, oo.trees))))))))))
  }

  def extractor(using ctx: inox.Context) =
    if (ctx.options.findOptionOrDefault(optFullImperative)) fullImperative
    else if (ctx.options.findOptionOrDefault(optOldAliasing)) oldImperative
    else defaultImperative
}
