/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*

/** Handles the definitions that only GenC sees: the `@ignore` definitions, which verification ignores, and the
 *  bodies of the `@extern` functions, of which verification only uses the contract.
 *
 *  When GenC runs, the frontend extracts the `@ignore` functions and the bodies of the `@extern` functions, for GenC
 *  to compile them. In any case, it extracts the `@ignore` constructor fields. Then:
 *
 *  - For verification, the `@ignore` functions and constructor fields are removed. Removing a field removes its
 *    argument in every construction of its class, and its accessors. The bodies of the `@extern` functions are erased.
 *  - For GenC, the `@extern` functions whose body is extracted are no longer `@extern`, unless they are implemented
 *    in C with `@cCode.function` or dropped with `@cCode.drop`.
 *
 *  For example, the array that holds the elements of
 *
 * {{{
 * case class LArray[T](@ignore private var data: Array[T], @ghost private var _toList: List[T]) {
 *   @extern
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
 *  `@extern` functions, which verification erases.
 *
 *  @param forGenC whether the symbols are prepared for GenC rather than for verification
 */
class GencVisibleDefinitions(override val s: Trees)(override val t: s.type, forGenC: Boolean)
                            (using override val context: inox.Context) extends ExtractionPipeline { self =>
  import s._

  override def invalidate(id: Identifier): Unit = ()

  /** Whether the definition is removed for verification. */
  private def isRemoved(flags: Seq[Flag]): Boolean = flags.contains(Ignore)

  private def hasBody(fd: FunDef): Boolean = exprOps.BodyWithSpecs(fd.fullBody).hasBody

  /** Whether the body of the function, which the frontend extracted for GenC, is erased for verification. */
  private def isErased(fd: FunDef): Boolean = fd.flags.contains(Extern) && hasBody(fd)

  /** Whether the function is implemented on the C side, or not compiled at all, whatever its body. */
  private def isManual(fd: FunDef): Boolean = fd.flags.exists(f => f.name == "cCode.function" || f.name == "cCode.drop")

  private def fieldOf(fd: FunDef): Option[Identifier] = fd.flags.collectFirst { case IsAccessor(Some(id)) => id }

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) = {
    given s.Symbols = symbols

    val removedFields: OrderedMap[Identifier, Seq[Boolean]] = symbols.classes.values.collect {
      case cd if cd.fields.exists(vd => isRemoved(vd.flags)) => cd.id -> cd.fields.map(vd => isRemoved(vd.flags))
    }.toOrderedMap
    val removedFieldIds: OrderedSet[Identifier] = symbols.classes.values.flatMap(_.fields.filter(vd => isRemoved(vd.flags)).map(_.id)).toOrderedSet

    // The accessors of a removed field are removed with it, whatever their annotations
    def isAccessorOfRemoved(fd: FunDef): Boolean = fieldOf(fd).exists(removedFieldIds)

    val removedFunIds: OrderedSet[Identifier] = symbols.functions.values.collect {
      case fd if isRemoved(fd.flags) || isAccessorOfRemoved(fd) => fd.id
    }.toOrderedSet

    if (removedFunIds.isEmpty && removedFields.isEmpty && !symbols.functions.values.exists(isErased))
      return (symbols, ExtractionSummary.NoSummary)

    if (forGenC) {
      // GenC compiles the extracted bodies of the `@extern` functions, which are thus no longer `@extern`
      val functions = symbols.functions.values.map { fd =>
        if (isErased(fd) && !isManual(fd)) fd.copy(flags = fd.flags.filterNot(_ == Extern)).copiedFrom(fd) else fd
      }
      return (symbols.withFunctions(functions.toSeq), ExtractionSummary.NoSummary)
    }

    def keep[A](removed: Seq[Boolean], as: Seq[A]): Seq[A] = as.zip(removed).collect { case (a, false) => a }

    class Remover(owner: FunDef) extends ConcreteOOSelfTreeTransformer(self.s, self.s) {
      private def illegal(tree: inox.ast.Trees#Tree, what: String): Nothing =
        throw MalformedStainlessCode(tree,
          s"$what is @ignore and can only be used in @ignore definitions and in the bodies of " +
          s"@extern functions, not in ${owner.id.asString}")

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
