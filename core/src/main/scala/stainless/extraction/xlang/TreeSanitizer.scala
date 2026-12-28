/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*

import scala.collection.mutable.ListBuffer

/** Inspect trees, detecting illegal structures. */
trait TreeSanitizer { self =>

  val trees: xlang.Trees
  import trees._

  val TypeOperator: inox.ast.TreeExtractor {
    val s: self.trees.type
    val t: self.trees.type
    type Source = Type
    type Target = Type
  } = {
    class TypeOperatorImpl(override val s: self.trees.type, override val t: self.trees.type)
      extends inox.ast.TreeExtractor {
      type Source = Type
      type Target = Type

      def unapply(t: Type): Option[(Seq[Type], Seq[Type] => Type)] = {
        val (ids, vs, es, tps, flags, builder) = deconstructor.deconstruct(t)
        Some((tps, tpss => builder(ids, vs, es, tpss, flags)))
      }
    }
    new TypeOperatorImpl(self.trees, self.trees)
  }


  /** Throw a [[MalformedStainlessCode]] exception when detecting an illegal pattern. */
  def check(symbols: Symbols)(using ctx: inox.Context): Seq[MalformedStainlessCode] = {
    val checks = List(
      new Preconditions(symbols, ctx),
      new IgnoredFields(symbols, ctx),
      new SettersOverrides(symbols, ctx),
      new GhostOverrides(symbols, ctx),
      new SealedClassesChildren(symbols, ctx),
      new UniformRecursion(symbols, ctx),
      new SoundEquality(symbols, ctx),
      new SoundInvariants(symbols, ctx),
      new AbstractValsOverride(symbols, ctx),
    )

    checks.flatMap(_.sanitize().distinct).sortBy(_.tree.getPos)
  }

  def enforce(symbols: Symbols)(using ctx: inox.Context): Seq[MalformedStainlessCode] = {
    import ctx.reporter

    val errors = check(symbols)
    if (!errors.isEmpty) {
      errors foreach { error =>
        reporter.error(error.tree.getPos, error.getMessage)
      }
    }
    errors
  }

  private abstract class Sanitizer(protected val symbols: Symbols, protected val context: inox.Context) {
    protected given givenPrinterOpts: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    def sanitize(): Seq[MalformedStainlessCode]
  }

  /** Check that setters are only overridden by other setters */
  private class SettersOverrides(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    override def sanitize(): Seq[MalformedStainlessCode] = {
      for {
        cd <- symbols.classes.values.toSeq
        id <- cd.methods(using symbols)
        if !symbols.getFunction(id).isSetter
        sid <- symbols.firstSuperMethod(id)
        if symbols.getFunction(sid).isSetter
      } yield MalformedStainlessCode(symbols.getFunction(id),
        "Cannot override a `var` accessor with a non-accessor method.")
    }
  }

  /** Check that methods are only overridden by methods with the same ghostiness */
  private class GhostOverrides(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    override def sanitize(): Seq[MalformedStainlessCode] = {
      for {
        cd  <- symbols.classes.values.toSeq
        id  <- cd.methods(using symbols)
        sid <- symbols.firstSuperMethod(id)
        isGhostOverride = symbols.getFunction(id).isGhost
        isGhostSuper = symbols.getFunction(sid).isGhost
        if isGhostOverride != isGhostSuper
      } yield MalformedStainlessCode(
        symbols.getFunction(id),
        if (isGhostSuper) s"Cannot override ghost method ${sid.asString} with non-ghost method"
        else s"Cannot override non-ghost method ${sid.asString} with ghost method"
      )
    }
  }

  /** Check that sealed traits have children */
  private class SealedClassesChildren(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    import symbols.given
    private val hasLocalSubClasses: Identifier => Boolean =
      symbols.localClasses.flatMap(_.globalAncestors.map(_.id)).toOrderedSet

    def sanitize(): Seq[MalformedStainlessCode] = {
      for {
        cd <- symbols.classes.values.toSeq
        if cd.isAbstract && cd.isSealed && !hasLocalSubClasses(cd.id) && cd.children.isEmpty
      } yield MalformedStainlessCode(cd, "Illegal sealed abstract class with no children.")
    }
  }

  /** Check that the recursive occurrences of a class only instantiate it with type parameters or
    * ground types. Otherwise, e.g. with `case class Lam[A](body: Exp[Var[A]]) extends Exp[A]`,
    * the instantiations of the class grow without bound, which the solvers can't encode.
    */
  private class UniformRecursion(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    import symbols.given

    private def classTypes(tpe: Type): Set[ClassType] = typeOps.collect[ClassType] {
      case ct: ClassType => OrderedSet(ct)
      case _ => OrderedSet.empty
    } (tpe)

    private def enclosingTypeParams(id: Identifier): Seq[TypeParameter] =
      symbols.lookupClass(id).toSeq.flatMap(_.flags.collect { case IsMemberOf(owner) => owner })
        .flatMap(owner => enclosingTypeParams(owner) ++ symbols.lookupClass(owner).toSeq.flatMap(_.typeArgs))

    /** The class types in `tpe`, with their type arguments, preceded by those of their enclosing classes
      * for member classes, which they implicitly take (see [[MemberClasses]]). */
    private def classTypesWithArgs(tpe: Type): Set[(ClassType, Seq[Type])] = typeOps.collect[(ClassType, Seq[Type])] {
      case PathType(path, ct) =>
        val subst = outerTypeSubst(path, ct.id)
        OrderedSet(ct -> (enclosingTypeParams(ct.id).map(tp => subst.getOrElse(tp, tp)) ++ ct.tps))
      case ct: ClassType => OrderedSet(ct -> ct.tps)
      case _ => OrderedSet.empty
    } (tpe)

    // The classes of a hierarchy end up in the same datatype, so they all depend on each other
    private val successors: Map[Identifier, Set[Identifier]] = symbols.classes.values.map { cd =>
      cd.id -> (cd.fields.flatMap(vd => classTypes(vd.tpe)).map(_.id) ++
        cd.parents.map(_.id) ++ cd.children.map(_.id)).toOrderedSet
    }.toOrderedMap

    private def reaches(from: Identifier, to: Identifier): Boolean = {
      val seen = scala.collection.mutable.LinkedHashSet(from)
      var next = List(from)
      while (next.nonEmpty) {
        next = next.flatMap(id => successors.getOrElse(id, OrderedSet.empty)).filter(seen.add)
      }
      seen(to)
    }

    def sanitize(): Seq[MalformedStainlessCode] = {
      for {
        cd <- symbols.classes.values.toSeq
        vd <- cd.fields
        (ct, tps) <- classTypesWithArgs(vd.tpe).toSeq.sortBy(_.toString)
        if tps.exists(tp => !tp.isInstanceOf[TypeParameter] && typeOps.typeParamsOf(tp).nonEmpty)
        if reaches(ct.id, cd.id)
      } yield MalformedStainlessCode(vd,
        s"Non-uniform recursive types are not supported: ${ClassType(ct.id, tps).asString} refers back to ${cd.id.asString}, " +
        "so its type arguments must be type parameters or types without type parameters")
    }
  }

  /* This detects both multiple `require` and `require` after `decreases`. */
  private class Preconditions(override val trees: self.trees.type, syms: Symbols, ctx: inox.Context)
    extends Sanitizer(syms, ctx) with OOSelfTreeTraverser {

    def this(syms: Symbols, ctx: inox.Context) = this(self.trees, syms, ctx)

    private var errors: ListBuffer[MalformedStainlessCode] = ListBuffer.empty

    def sanitize(): Seq[MalformedStainlessCode] = {
      errors = ListBuffer.empty
      symbols.functions.values.toSeq.foreach(traverse)
      errors.toSeq
    }

    def checkBodyWithSpecs(fullBody: Expr, kindsWhitelist: Option[Set[exprOps.SpecKind]]): Unit = {
      val specced = exprOps.BodyWithSpecs(fullBody)
      kindsWhitelist.foreach { allowedKinds =>
        specced.specs.foreach(spec =>
          if (!allowedKinds.contains(spec.kind))
            errors += MalformedStainlessCode(fullBody, s"Unexpected `${spec.kind.name}` specification.")
        )
      }
      specced.specs
        .filter(spec => spec.kind != exprOps.PreconditionKind && spec.kind != exprOps.LetKind)
        .orderedGroupBy(_.kind).map { case (kind, specs) =>
          if (specs.length > 1)
            errors += MalformedStainlessCode(fullBody, s"Duplicate `${kind.name}` specification.")
        }
      specced.specs.foreach(s => s.traverse(this))
      specced.bodyOpt.foreach(traverse)
    }

    override def traverse(fd: FunDef): Unit = {
      traverse(fd.id)
      fd.tparams.foreach(traverse)
      fd.params.foreach(traverse)
      traverse(fd.returnType)
      checkBodyWithSpecs(fd.fullBody, kindsWhitelist = None)
      fd.flags.foreach(traverse)
    }

    val misplacedSpec = "This error message might occur when a function has return type Unit while its body has another type"

    override def traverse(e: Expr): Unit = e match {
      case e: Require =>
        errors += MalformedStainlessCode(e, s"Unexpected `require`. ($misplacedSpec).")

      case e: Decreases =>
        errors += MalformedStainlessCode(e, s"Unexpected `decreases` ($misplacedSpec).")

      case e: Ensuring =>
        errors += MalformedStainlessCode(e, s"Unexpected `ensuring` ($misplacedSpec).")

      case wh @ While(cond, body, optInv, optWeakInv, flags) =>
        traverse(cond)
        checkBodyWithSpecs(body, kindsWhitelist = Some(OrderedSet(exprOps.MeasureKind)))
        optInv.foreach(traverse)
        optWeakInv.foreach(traverse)
        flags.foreach(traverse)

      case e: LetRec =>
        // Traverse LocalFunDef independently
        e.fds.foreach { case LocalFunDef(id, tparams, params, returnType, fullBody, flags) =>
          traverse(id)
          tparams.foreach(traverse)
          params.foreach(traverse)
          traverse(returnType)
          checkBodyWithSpecs(fullBody, kindsWhitelist = None)
          flags.foreach(traverse)
        }

        traverse(e.body)

      case e: Lambda =>
        e.params.foreach(traverse)
        checkBodyWithSpecs(e.body, kindsWhitelist = Some(OrderedSet(exprOps.PreconditionKind)))

      case _ => super.traverse(e)
    }
  }

  /** Detects accesses to @ignored fields
    *
    * The `@ignore @gencVisible` fields are removed for verification (see [[GencVisibleDefinitions]]), along with
    * their arguments in the constructions of their class, which are thus allowed anywhere. Their accesses are allowed
    * in the `@gencVisible` functions, which are removed or erased for verification, and in their own accessors.
    */
  private class IgnoredFields(override val trees: self.trees.type, syms: Symbols, ctx: inox.Context)
    extends Sanitizer(syms, ctx) with OOSelfTreeTraverser {
    import symbols.given

    def this(syms: Symbols, ctx: inox.Context) = this(self.trees, syms, ctx)

    private var errors: ListBuffer[MalformedStainlessCode] = ListBuffer.empty

    override def sanitize(): Seq[MalformedStainlessCode] = {
      errors = ListBuffer.empty
      symbols.functions.values.toSeq.filterNot(isGencVisibleOnly).foreach(traverse)
      errors.toSeq
    }

    private def isGencVisibleField(field: ValDef): Boolean = (field.flags contains Ignore) && (field.flags contains GencVisible)

    /** Whether verification never sees the body of `fd`, which only GenC compiles. */
    private def isGencVisibleOnly(fd: FunDef): Boolean =
      (fd.flags contains GencVisible) || (fd.flags.collectFirst { case IsAccessor(Some(id)) => id } match {
        case Some(id) => fd.flags.collectFirst { case IsMethodOf(cid) => cid }
          .flatMap(symbols.lookupClass).exists(_.fields.exists(f => f.id == id && isGencVisibleField(f)))
        case None => false
      })

    private def ignoredFieldError(e: Expr, field: ValDef): MalformedStainlessCode =
      if (isGencVisibleField(field))
        MalformedStainlessCode(e, s"Cannot access @ignore @gencVisible field `${field.id.asString}` outside of " +
          "@extern @gencVisible and @ignore @gencVisible functions.")
      else MalformedStainlessCode(e, s"Cannot access ignored field `${field.id.asString}` from non-extern context.")

    private def isFieldAccessor(id: Identifier): Boolean =
      symbols.getFunction(id).isAccessor

    override def traverse(e: Expr): Unit = e match {
      case ClassSelector(obj, selector) =>
        val ct = obj.getType.asInstanceOf[ClassType]
        ct.getField(selector) match {
          case None =>
            errors += MalformedStainlessCode(e, s"Cannot find field `${selector.asString}` of class ${ct.asString}.")
          case Some(field) if field.flags contains Ignore =>
            errors += ignoredFieldError(e, field)
          case _ =>
            super.traverse(e)
        }

      case MethodInvocation(rec, id, tps, args) if isFieldAccessor(id) =>
        symbols.getFunction(id).flags collectFirst { case IsAccessor(Some(id)) => id } match {
          case Some(id) if rec.getType.isInstanceOf[ClassType] =>
            val ct = rec.getType.asInstanceOf[ClassType]
            ct.getField(id) match {
              case Some(field) if field.flags contains Ignore =>
                errors += ignoredFieldError(e, field)
              case None if symbols.lookupFunction(id).exists(_.flags contains Ignore) =>
                errors += MalformedStainlessCode(e, s"Cannot access ignored field `${id.asString}` from non-extern context.")
              case _ =>
                super.traverse(e)
            }
          case _ =>
            super.traverse(e)
        }

      case ClassConstructor(ct, args) =>
        ct.lookupClass match {
          case None =>
            errors += MalformedStainlessCode(e, s"Cannot find class for type `${ct.asString}`.")

          case Some(tcd) if tcd.fields.exists(f => (f.flags contains Ignore) && !isGencVisibleField(f)) =>
            val ignoredFields = tcd.fields.filter(f => (f.flags contains Ignore) && !isGencVisibleField(f)).map(_.id.asString).mkString(", ")
            errors += MalformedStainlessCode(e,
              s"Cannot build an instance of a class with ignored fields in non-extern context " +
              s"(${ct.asString} has ignored fields: $ignoredFields)."
            )

          case _ => super.traverse(e)
        }

      case _ => super.traverse(e)
    }
  }

  /** Disallow equality tests between lambdas and non-sealed abstract classes in non-ghost code */
  private class SoundEquality(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) { sanitizer =>
    import symbols.given
    val PEDANTIC = false

    var errors: ListBuffer[MalformedStainlessCode] = ListBuffer.empty

    override def sanitize(): Seq[MalformedStainlessCode] = {
      errors = ListBuffer.empty
      symbols.functions.values.toSeq.foreach(ghostTraverser.traverse)
      errors.toSeq
    }

    val hasLocalSubClasses: Identifier => Boolean =
      symbols.localClasses.flatMap(_.globalAncestors.map(_.id)).toOrderedSet

    def isOrHasNonSealedAncestors(ct: ClassType): Boolean = {
      val ancestors = (ct.tcd +: ct.tcd.ancestors)
      // TODO(gsps): Speed up the check on anyHeapRef (at least move last?)
      // A ghost trait is erased (see [[methods.GhostTraits]]): it can only be extended, never compared
      ancestors.exists { tcd =>
        val names = tcd.cd.flags.map(_.name)
        !methods.GhostTraits.isGhostTrait(names) && !names.contains("anyHeapRef") && tcd.cd.isAbstract && !tcd.cd.isSealed
      }
    }

    val ghostTraverser = new GhostTraverserImpl(self.trees)(using sanitizer.symbols)

    class GhostTraverserImpl(override val trees: self.trees.type)(using override val symbols: sanitizer.symbols.type)
      extends xlang.GhostTraverser {
      import trees._

      override def traverse(e: Expr, ctx: GhostContext): Unit = e match {
        case Equals(lhs, rhs) if !ctx.isGhost =>
          def rec(tp: Type): Unit = tp match {
            case tp if PEDANTIC && typeOps.isParametricType(tp) =>
              errors += MalformedStainlessCode(e,
                s"Testing parametric types for equality, use the === method of the Eq typeclass instead")

            case ct: ClassType if hasLocalSubClasses(ct.id) =>
              errors += MalformedStainlessCode(e,
                "Testing classes with local subclasses for equality in non-ghost code is unsound")

            case ct: ClassType if isOrHasNonSealedAncestors(ct) =>
              errors += MalformedStainlessCode(e,
                "Testing classes with non sealed ancestors for equality in non-ghost code is unsound")

            case lct: LocalClassType =>
              errors += MalformedStainlessCode(e,
                "Testing local classes for equality in non-ghost code is unsound")

            case ft: FunctionType =>
              errors += MalformedStainlessCode(e, "Testing lambdas for equality in non-ghost code is unsound")

            case tp =>
              val TypeOperator(es, _) = tp: @unchecked
              es.foreach(rec)
          }

          rec(lhs.getType)
          rec(rhs.getType)

        case _ => super.traverse(e, ctx)
      }
    }
  }

  /** Check that invariants only refer to the fields of their enclosing class, and not methods */
  private class SoundInvariants(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    import symbols.given
    var errors: ListBuffer[MalformedStainlessCode] = ListBuffer.empty

    override def sanitize(): Seq[MalformedStainlessCode] = {
      errors = ListBuffer.empty
      symbols.functions.values.filter(_.isInvariant).foreach(check)
      errors.toSeq
    }

    private def check(inv: FunDef): Unit = {
      if (inv.hasPrecondition) {
        errors += MalformedStainlessCode(inv, "Invariants cannot have preconditions")
      }

      if (inv.hasPostcondition) {
        errors += MalformedStainlessCode(inv, "Invariants cannot have postconditions")
      }

      if (!inv.isMethod) {
        errors += MalformedStainlessCode(inv, "Only methods of a class can be annotated with @invariant")
      }

      checkThisUsage(inv.fullBody)
    }

    private def isAccessor(id: Identifier): Boolean = {
      symbols.getFunction(id).isAccessor
    }

    private def checkThisUsage(c: MatchCase): Unit = {
      c.optGuard.foreach(checkThisUsage)
      checkThisUsage(c.rhs)
    }

    private def checkThisUsage(e: Expr): Unit = {
      e match {
        case ClassSelector(Annotated(body, _), sel) => checkThisUsage(ClassSelector(body, sel))
        case ClassSelector(This(_), _)              => ()
        case LocalClassSelector(LocalThis(_), _, _) => ()

        case MethodInvocation(This(_), id, _, args) if isAccessor(id) =>
          args.foreach(checkThisUsage)

        case LocalMethodInvocation(LocalThis(_), vd, _, _, args) if isAccessor(vd.id) =>
          args.foreach(checkThisUsage)

        case MatchExpr(_: This | _: LocalThis, cases) =>
          cases.foreach {
            case c if c.pattern.binder.isDefined =>
              errors += MalformedStainlessCode(c, "Binding `this` in a match case within an invariant is unsound")
            case c if c.pattern.isInstanceOf[UnapplyPattern] =>
              errors += MalformedStainlessCode(c, "Matching `this` against an unapply pattern within an invariant is unsound")
            case _ => ()
          }

          cases.foreach(checkThisUsage)

        case t: This =>
          errors += MalformedStainlessCode(t, "Calling a method or function on `this` within an invariant is unsound")
        case l: LocalThis =>
          errors += MalformedStainlessCode(l, "Calling a method or function on `this` within an invariant is unsound")

        case e =>
          val Operator(es, _) = e: @unchecked
          es.foreach(checkThisUsage)
      }
    }
  }

  /** Check that abstract vals are only overridden by constructor parameters */
  private class AbstractValsOverride(syms: Symbols, ctx: inox.Context) extends Sanitizer(syms, ctx) {
    import symbols.given
    var errors: ListBuffer[MalformedStainlessCode] = ListBuffer.empty

    override def sanitize(): Seq[MalformedStainlessCode] = {
      errors = ListBuffer.empty
      symbols.classes.values.filter(_.isAbstract).foreach(check)
      errors.toSeq
    }

    private def symbolOf(defn: Definition): Symbol =
      defn.id.asInstanceOf[SymbolIdentifier].symbol


    private def check(cd: ClassDef): Unit = {

      // `val` in abstract classes can only be overridden by a constructor parameter
      val abstractFields = cd.methods
        .map(symbols.getFunction)
        .filter(fd => fd.isAbstract && fd.isGetter)
        .map(fd => symbolOf(fd) -> fd)
        .toOrderedMap

      val abstractFieldSymbols = abstractFields.keys.toOrderedSet

      cd.descendants.foreach {
        case desc if desc.isAbstract =>
          val methods = desc.methods
            .map(symbols.getFunction)
            .map(fd => symbolOf(fd) -> fd)
            .toOrderedMap

          val methodSymbols = methods.keys.toOrderedSet

          val wrongOverrides = methodSymbols & abstractFieldSymbols
          wrongOverrides foreach { sym =>
            errors += MalformedStainlessCode(methods(sym),
              s"Abstract values can only be overridden in concrete subclasses (with a field)")
          }

        case desc =>
          val methods = desc.methods.map(symbols.getFunction)
          val fieldSymbols = desc.fields.map(symbolOf).toOrderedSet
          val accessorSymbols = desc.fields.map { vd =>
            val accessor = methods.find { fd => fd.isGetter && fd.isAccessor(vd.id) }
            symbolOf(accessor.get) // Safe: All fields have accessors
          }

          val allSymbols = fieldSymbols ++ accessorSymbols

          if (!abstractFieldSymbols.subsetOf(allSymbols)) {
            val missing = abstractFieldSymbols -- allSymbols
            val vals = missing.map(abstractFields(_)).map(_.id.asString).mkString("`", "`, `", "`")
            errors += MalformedStainlessCode(desc, s"Abstract values $vals must be overridden with fields in concrete subclass")
          }
      }
    }
  }
}

object TreeSanitizer {
  def apply(tr: xlang.Trees)(using inox.Context): TreeSanitizer { val trees: tr.type } = {
    class Impl(override val trees: tr.type) extends TreeSanitizer
    new Impl(tr)
  }
}
