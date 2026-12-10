/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*

/** Handles the definitions annotated with `@gencVisible`, which GenC compiles while verification ignores them or
 *  only uses their contract.
 *
 *  The frontend extracts these definitions as any other, whether GenC runs or not, so that the symbols do not depend
 *  on the components that run. The other `@ignore` definitions and `@extern` bodies are not extracted at all. Then:
 *
 *  - For verification, the `@ignore @gencVisible` functions and constructor fields are removed. Removing a field
 *    removes its argument in every construction of its class, and its accessors. The bodies of the
 *    `@extern @gencVisible` functions are erased, local functions and methods of local classes included.
 *  - For GenC, the `@extern @gencVisible` functions are no longer `@extern`, unless they are implemented in C with
 *    `@cCode.function` or dropped with `@cCode.drop`.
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
 *  Without any `@gencVisible` definition, the phase leaves the symbols as they are.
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

  private def hasBody(fullBody: Expr): Boolean = exprOps.BodyWithSpecs(fullBody).hasBody

  /** Whether the body of the function, which the frontend extracted for GenC, is erased for verification. */
  private def isErased(flags: Seq[Flag], fullBody: Expr): Boolean =
    isGencVisible(flags) && flags.contains(Extern) && hasBody(fullBody)

  private def isErased(fd: FunDef): Boolean = isErased(fd.flags, fd.fullBody)

  /** Whether the function is implemented on the C side, or not compiled at all, whatever its body. */
  private def isManual(flags: Seq[Flag]): Boolean = flags.exists(f => f.name == "cCode.function" || f.name == "cCode.drop")

  /** For verification: erases the body of an `@extern @gencVisible` function, of which only the contract remains. */
  private def erase(fd: FunDef): FunDef =
    if (isErased(fd)) {
      val specced = exprOps.BodyWithSpecs(fd.fullBody)
      fd.copy(fullBody = specced.withBody(NoTree(fd.returnType).copiedFrom(fd.fullBody)).reconstructed).copiedFrom(fd)
    } else fd

  /** For GenC: an `@extern @gencVisible` function, whose body GenC compiles, is no longer `@extern`. */
  private def compile(fd: FunDef): FunDef =
    if (isErased(fd) && !isManual(fd.flags)) fd.copy(flags = fd.flags.filterNot(_ == Extern)).copiedFrom(fd) else fd

  /** Applies `f` to the local functions and to the methods of the local classes that `e` directly declares.
   *  These functions can be `@gencVisible` too. */
  private def mapLocals(e: Expr)(f: FunDef => FunDef): Expr = {
    // The flag is dropped, as the lowering of these trees only drops the one of the functions of the symbols
    def rewrite(fd: FunDef): FunDef = {
      val res = f(fd)
      res.copy(flags = res.flags.filterNot(_ == GencVisible)).copiedFrom(res)
    }
    e match {
      case LetRec(fds, body) =>
        LetRec(fds.map { lfd =>
          val fd = rewrite(new FunDef(lfd.id, lfd.tparams, lfd.params, lfd.returnType, lfd.fullBody, lfd.flags).copiedFrom(lfd))
          lfd.copy(fullBody = fd.fullBody, flags = fd.flags).copiedFrom(lfd)
        }, body).copiedFrom(e)
      case LetClass(classes, body) =>
        LetClass(classes.map { lcd =>
          lcd.copy(methods = lcd.methods.map(md => LocalMethodDef(rewrite(md.toFunDef)).copiedFrom(md))).copiedFrom(lcd)
        }, body).copiedFrom(e)
      case _ => e
    }
  }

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

    check(symbols, isAccessorOfRemoved)

    // Without `@gencVisible` definitions, local ones included, the symbols are left as they are
    if (removedFunIds.isEmpty && removedFields.isEmpty && !symbols.functions.values.exists(hasGencVisible))
      return (symbols, ExtractionSummary.NoSummary)

    if (forGenC) {
      // GenC compiles the bodies of the `@extern @gencVisible` functions, which are thus no longer `@extern`
      object compiler extends ConcreteOOSelfTreeTransformer(self.s, self.s) {
        override def transform(e: Expr): Expr = super.transform(mapLocals(e)(compile))
      }
      val functions = symbols.functions.values.map(fd => compiler.transform(compile(fd)))
      return (symbols.withFunctions(functions.toSeq), ExtractionSummary.NoSummary)
    }

    def keep[A](removed: Seq[Boolean], as: Seq[A]): Seq[A] = as.zip(removed).collect { case (a, false) => a }

    class Remover(owner: FunDef) extends ConcreteOOSelfTreeTransformer(self.s, self.s) {
      private def illegal(tree: inox.ast.Trees#Tree, what: String): Nothing =
        throw MalformedStainlessCode(tree,
          s"$what is @ignore @gencVisible and can only be used in @ignore @gencVisible definitions and in the " +
          s"bodies of @extern @gencVisible functions, not in ${owner.id.asString}")

      override def transform(e: Expr): Expr = e match {
        case ClassConstructor(ct, args) if removedFields.contains(ct.id) =>
          ClassConstructor(transform(ct).asInstanceOf[ClassType], keep(removedFields(ct.id), args).map(transform)).copiedFrom(e)
        case ClassSelector(_, id) if removedFieldIds(id) => illegal(e, s"Field ${id.asString}")
        case FieldAssignment(_, id, _) if removedFieldIds(id) => illegal(e, s"Field ${id.asString}")
        case FunctionInvocation(id, _, _) if removedFunIds(id) => illegal(e, s"Function ${id.asString}")
        case MethodInvocation(_, id, _, _) if removedFunIds(id) => illegal(e, s"Method ${id.asString}")
        // The bodies of the local `@extern @gencVisible` functions are erased before they are checked
        case _: LetRec | _: LetClass => super.transform(mapLocals(e)(erase))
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

    // Nothing is `@gencVisible` after this phase: the functions that remain no longer have the flag
    val functions = symbols.functions.values.filterNot(fd => removedFunIds(fd.id)).map { fd =>
      val erased = erase(fd)
      new Remover(fd).transform(erased.copy(flags = erased.flags.filterNot(_ == GencVisible)).copiedFrom(erased))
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

  /** Whether the function is `@gencVisible`, or declares a local function or a method of a local class that is. */
  private def hasGencVisible(fd: FunDef): Boolean = isGencVisible(fd.flags) || {
    var found = false
    object finder extends ConcreteOOSelfTreeTraverser {
      override def traverse(e: Expr): Unit = e match {
        case _ if found => ()
        case LetRec(fds, _) if fds.exists(lfd => isGencVisible(lfd.flags)) => found = true
        case LetClass(classes, _) if classes.exists(_.methods.exists(md => isGencVisible(md.flags))) => found = true
        case _ => super.traverse(e)
      }
    }
    finder.traverse(fd.fullBody)
    found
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
        throw MalformedStainlessCode(cd, s"@gencVisible cannot annotate class ${cd.id.asString}, only its functions and fields")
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
