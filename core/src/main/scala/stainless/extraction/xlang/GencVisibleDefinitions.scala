/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*

/** Handles the definitions annotated with `@gencVisible`, which GenC compiles while verification ignores them or
 *  only uses their contract:
 *
 *  - `@ignore @gencVisible` functions and constructor fields are removed for verification, and kept for GenC.
 *    Removing a field removes its argument in every construction of its class, and its accessors.
 *  - `@extern @gencVisible` functions have their body erased for verification, as other `@extern` functions,
 *    while GenC compiles their body, which the frontend extracts as any other body.
 *
 *  For example, the array that holds the elements of
 *
 * {{{
 * case class LArray[T](@ignore @gencVisible private var data: Array[T], @ghost private var _toList: List[T]) {
 *   @extern @gencVisible
 *   def apply(i: Int): T = {
 *     require(0 <= i && i < size)
 *     data(i)
 *   }.ensuring(_ == _toList(i))
 * }
 * }}}
 *
 *  is invisible to verification, which sees `LArray[T](_toList: List[T])` and the contract of `apply`, and GenC
 *  compiles `LArray` into a structure holding the array, whose ghost list it drops, and `apply` into an access to it.
 *
 *  The definitions removed for verification can only be used in other removed definitions and in the bodies of
 *  `@extern @gencVisible` functions, which verification erases.
 *
 *  @param forGenC whether the symbols are prepared for GenC rather than for verification
 */
class GencVisibleDefinitions(override val s: Trees)(override val t: s.type, forGenC: Boolean)
                            (using override val context: inox.Context) extends ExtractionPipeline { self =>
  import s._

  override def invalidate(id: Identifier): Unit = ()

  private def isGencVisible(flags: Seq[Flag]): Boolean = flags.contains(GencVisible)

  /** Whether the definition is removed for verification. */
  private def isRemoved(flags: Seq[Flag]): Boolean = isGencVisible(flags) && flags.contains(Ignore)

  /** Whether the body of the function is erased for verification. */
  private def isErased(fd: FunDef): Boolean = isGencVisible(fd.flags) && fd.flags.contains(Extern)

  private def fieldOf(fd: FunDef): Option[Identifier] = fd.flags.collectFirst { case IsAccessor(Some(id)) => id }

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) = {
    given s.Symbols = symbols

    val removedFields: OrderedMap[Identifier, Seq[Boolean]] = symbols.classes.values.collect {
      case cd if cd.fields.exists(vd => isRemoved(vd.flags)) => cd.id -> cd.fields.map(vd => isRemoved(vd.flags))
    }.toOrderedMap
    val removedFieldIds: OrderedSet[Identifier] = symbols.classes.values.flatMap(_.fields.filter(vd => isRemoved(vd.flags)).map(_.id)).toOrderedSet

    // The accessors of a removed field are removed with it, whatever their annotations
    def isAccessorOfRemoved(fd: FunDef): Boolean = fieldOf(fd).exists(removedFieldIds)

    check(symbols, isAccessorOfRemoved)

    if (!symbols.functions.values.exists(fd => isGencVisible(fd.flags)) && removedFields.isEmpty)
      return (symbols, ExtractionSummary.NoSummary)

    if (forGenC) {
      // GenC compiles the body of the `@extern @gencVisible` functions, which are thus no longer `@extern`
      val functions = symbols.functions.values.map { fd =>
        if (isErased(fd)) fd.copy(flags = fd.flags.filterNot(_ == Extern)).copiedFrom(fd) else fd
      }
      return (symbols.withFunctions(functions.toSeq), ExtractionSummary.NoSummary)
    }

    val removedFunIds: OrderedSet[Identifier] = symbols.functions.values.collect {
      case fd if isRemoved(fd.flags) || isAccessorOfRemoved(fd) => fd.id
    }.toOrderedSet

    def keep[A](removed: Seq[Boolean], as: Seq[A]): Seq[A] = as.zip(removed).collect { case (a, false) => a }

    class Remover(owner: FunDef) extends ConcreteOOSelfTreeTransformer(self.s, self.s) {
      private def illegal(tree: inox.ast.Trees#Tree, what: String): Nothing =
        throw MalformedStainlessCode(tree,
          s"$what is @ignore @gencVisible and can only be used in such definitions and in the bodies of " +
          s"@extern @gencVisible functions, not in ${owner.id.asString}")

      override def transform(e: Expr): Expr = e match {
        case ClassConstructor(ct, args) if removedFields.contains(ct.id) =>
          ClassConstructor(transform(ct).asInstanceOf[ClassType], keep(removedFields(ct.id), args).map(transform)).copiedFrom(e)
        case ClassSelector(_, id) if removedFieldIds(id) => illegal(e, s"Field ${id.asString}")
        case FieldAssignment(_, id, _) if removedFieldIds(id) => illegal(e, s"Field ${id.asString}")
        case FunctionInvocation(id, _, _) if removedFunIds(id) => illegal(e, s"Function ${id.asString}")
        case MethodInvocation(_, id, _, _) if removedFunIds(id) => illegal(e, s"Method ${id.asString}")
        case _ => super.transform(e)
      }

      override def transform(pat: Pattern): Pattern = pat match {
        case ClassPattern(binder, ct, subPatterns) if removedFields.contains(ct.id) =>
          val (removed, kept) = subPatterns.zip(removedFields(ct.id)).partition(_._2)
          removed.map(_._1).foreach {
            case WildcardPattern(None) => ()
            case p => illegal(p, "The field matched by this pattern")
          }
          ClassPattern(binder.map(transform), transform(ct).asInstanceOf[ClassType], kept.map(p => transform(p._1))).copiedFrom(pat)
        case _ => super.transform(pat)
      }
    }

    val functions = symbols.functions.values.filterNot(fd => removedFunIds(fd.id)).map { fd =>
      val erased =
        if (isErased(fd)) {
          val specced = exprOps.BodyWithSpecs(fd.fullBody)
          fd.copy(fullBody = specced.withBody(NoTree(fd.returnType).copiedFrom(fd.fullBody)).reconstructed).copiedFrom(fd)
        } else fd
      new Remover(fd).transform(erased)
    }

    val classes = symbols.classes.values.map { cd =>
      removedFields.get(cd.id).fold(cd)(removed => cd.copy(fields = keep(removed, cd.fields)).copiedFrom(cd))
    }

    val newSymbols = NoSymbols
      .withFunctions(functions.toSeq)
      .withSorts(symbols.sorts.values.toSeq)
      .withClasses(classes.toSeq)
      .withTypeDefs(symbols.typeDefs.values.toSeq)

    (newSymbols, ExtractionSummary.NoSummary)
  }

  /** Checks that `@gencVisible` annotates `@ignore` or `@extern` functions, and `@ignore` constructor fields. */
  private def check(symbols: s.Symbols, isAccessorOfRemoved: FunDef => Boolean): Unit = {
    for (fd <- symbols.functions.values if isGencVisible(fd.flags) && !isAccessorOfRemoved(fd)) {
      if (!fd.flags.contains(Ignore) && !fd.flags.contains(Extern))
        throw MalformedStainlessCode(fd, s"@gencVisible function ${fd.id.asString} must also be @ignore or @extern")
      if (fd.flags.contains(Ignore) && fd.flags.contains(Extern))
        throw MalformedStainlessCode(fd, s"@gencVisible function ${fd.id.asString} cannot be both @ignore and @extern")
    }
    for (cd <- symbols.classes.values) {
      if (isGencVisible(cd.flags))
        throw MalformedStainlessCode(cd, s"@gencVisible cannot annotate class ${cd.id.asString}, only its functions and constructor fields")
      for (vd <- cd.fields if isGencVisible(vd.flags) && !vd.flags.contains(Ignore))
        throw MalformedStainlessCode(vd, s"@gencVisible field ${vd.id.asString} must also be @ignore")
    }
  }
}

object GencVisibleDefinitions {
  def apply(trees: xlang.Trees, forGenC: Boolean)(using inox.Context): ExtractionPipeline {
    val s: trees.type
    val t: trees.type
  } = {
    class Impl(override val s: trees.type, override val t: trees.type) extends GencVisibleDefinitions(s)(t, forGenC)
    new Impl(trees, trees)
  }
}
