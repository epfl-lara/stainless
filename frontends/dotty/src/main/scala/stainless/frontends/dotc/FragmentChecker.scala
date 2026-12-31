package stainless
package frontends.dotc

import inox.collections.*

import dotty.tools.dotc._
import core._
import Symbols._
import Contexts.{Context => DottyContext}
import ast.Trees
import Types._
import Trees._
import ast.tpd
import Flags._
import Annotations._
import Denotations._
import StdNames._
import Names._
import util.SourcePosition
import transform.TypeTestsCasts

import scala.collection.mutable

/**
 * This class contains a traverser that rejects Scala programs that don't fit in the
 * Verifiable Scala or ImperativeScala fragments.
 *
 * Some interesting cases:
 *
 *  - pattern match variables are fresh variables that have to "inherit" the @ghost annotation
 *    from the corresponding case class field
 *  - case classes generate a large number of synthetic methods that need to be patched with @ghost
 *    in cases where there are @ghost parameters
 *  - some case class synthetics will contain invalid accesses to ghost code (i.e. methods equals and unapply)
 *    but we don't report the errors in synthetic code. This is harmless and the ghost code will be
 *    removed as usual
 *
 * This class mutates some symbols by adding the @ghost annotation (see cases above). The AST is not changed.
 */
class FragmentChecker(inoxCtx: inox.Context)(using override val dottyCtx: DottyContext) extends ASTExtractors {

  import ExpressionExtractors._
  import StructuralExtractors._

  private val errors = mutable.LinkedHashSet.empty[(Int, Int, String)]

  /**
   * Report an error, unless there is already an error with the same message reported in an enclosing position.
   */
  private def reportError(pos: SourcePosition, msg: String): Unit = {
    if (!pos.span.exists) {
      inoxCtx.reporter.error(pos, msg)
    } else if (!errorsEnclosing(pos.start, pos.end)(msg)) {
      inoxCtx.reporter.error(pos, msg)
      errors += ((pos.start, pos.end, msg))
    }
  }

  /** Is `sym` an `equals(Any)` method written by the user? */
  private def isUserEquals(sym: Symbol)(using DottyContext): Boolean =
    sym.name == nme.equals_ && (sym `is` Method) && !(sym `isOneOf` (Synthetic | Deferred)) && sym.owner.isClass &&
      sym.owner != defn.AnyClass && sym.owner != defn.ObjectClass &&
      (sym.info.paramInfoss match {
        case List(List(tpe)) => tpe =:= defn.AnyType
        case _ => false
      })

  private def errorsEnclosing(start: Int, end: Int): Set[String] = {
    errors.flatMap { case (s, e, msg) =>
      if (s <= start && end <= e) Some(msg)
      else None
    }.toOrderedSet
  }

  def hasErrors(): Boolean = errors.nonEmpty

  def ghostPropagater(tree: tpd.Tree): Unit = (new GhostManagement.GhostAnnotationPropagater)((), tree)
  def ghostChecker(tree: tpd.Tree): Unit = (new GhostManagement.GhostAnnotationChecker)((), tree)

  def checker(tree: tpd.Tree): Unit = (new Checker)((), tree)

  private def ctorFieldsOf(clsInfo: ClassInfo): List[Symbol] = {
    // Note: we do filter over clsInfo.fields (defined in Types) because the order of the fields is not kept.
    // Instead, we employ decls because the order is preserved
    clsInfo.decls.iterator.filter(s => !(s `is` Method) && ((s `is` ParamAccessor) || (s `is` CaseAccessor))).toList
  }

  /** Whether the values of `tpe` are Stainless exceptions: instances of `stainless.lang.Exception`, possibly
    * through one of the Java exceptions extracted as Stainless classes, but through no other Java class.
    */
  private def isStainlessException(tpe: Type): Boolean = (tpe <:< exceptionSym.typeRef) || {
    val cls = tpe.widen.classSymbol
    cls.isClass && cls.asClass.baseClasses
      .find(base => base == exceptionSym || base.is(JavaDefined))
      .exists(base => base == exceptionSym || javaExceptions.contains(base))
  }

  // Note: we wrap Symbols into an Option to emphasize the fact that the symbol may not exist
  // and that care must be taken in case it does not.
  private def getClassIfDefinedOrNone(cls: String)(using DottyContext): Option[ClassSymbol] = {
    val sym = getClassIfDefined(cls)
    if (sym.exists) Some(sym.asClass) else None
  }

  private def getModuleIfDefinedOrNone(mod: String)(using DottyContext): Option[Symbol] = {
    val sym = getModuleIfDefined(mod)
    if (sym.exists) Some(sym) else None
  }

  private def getModuleClassIfDefinedOrNone(cls: String)(using DottyContext): Option[Symbol] =
    getModuleIfDefinedOrNone(cls).map(_.moduleClass)

  private def getPackageIfDefinedOrNone(pkg: String)(using DottyContext): Option[Symbol] = {
    val name = termName(pkg)
    val ref = staticRef(name, generateStubs = false, isPackage = true)
    if (ref.exists) Some(ref.requiredSymbol("package", name)(_.is(Package)).asTerm)
    else None
  }

    object GhostManagement {
      private val ghostAnnotation = getClassIfDefinedOrNone("stainless.annotation.ghost")
      private val externAnnotation = getClassIfDefinedOrNone("stainless.annotation.extern")
      extension (sym: Symbol) {
        // An `erased` symbol (Scala's native soft keyword) is treated exactly like a `@ghost` symbol,
        // mirroring the equivalence made when extracting flags in ASTExtractors.getAnnotations.
        // Macro stubs (e.g. StringContext.s/f, whose declared body is never actually run: the
        // compiler substitutes the macro expansion at call sites instead) are excluded even when
        // `erased`: the flag there only means "this declaration itself is never called", not that
        // using the interpolator is proof-irrelevant/ghost.
        private def hasGhostAnnotation(using DottyContext): Boolean =
          (sym.isEffectivelyErased && !(sym `is` Inline) && !(sym `is` Macro)) ||
          ghostAnnotation.exists(ghostClassSymbol => sym.hasAnnotation(ghostClassSymbol))
        private def addGhostAnnotation()(using DottyContext): Unit = ghostAnnotation.foreach(ghostClassSymbol => sym.addAnnotation(ghostClassSymbol))
        private def removeGhostAnnotation()(using DottyContext): Unit = ghostAnnotation.foreach(ghostClassSymbol => sym.removeAnnotation(ghostClassSymbol))
        // @extern code is not verified/extracted by Stainless, so ghost-access restrictions
        // (which only make sense for code Stainless actually checks) should not apply inside it.
        // Externally-erased symbols (e.g. macro-only stdlib methods like StringContext.f) are thus
        // still usable from @extern code, same as from ghost code. Propagates from enclosing owners,
        // mirroring how `propagatedAnnotations` propagates @extern during extraction.
        private def hasExternAnnotation(using DottyContext): Boolean =
          externAnnotation.exists(externClassSymbol =>
            sym.hasAnnotation(externClassSymbol) || sym.ownersIterator.exists(_.hasAnnotation(externClassSymbol))
          )
      }
      /**
        * Tree traverser that propagates ghost annotations on synthesized members:
          - copy and apply methods: propagates ghost parameter annotations
          - unapply methods application
          - setters

        * see inline comments for more information.
        * 
        * This has to run as a separate tree traversal to avoid cases where an application of a function is 
        * checked for ghost validity before the annotations had been propagated. 
        * See https://github.com/epfl-lara/stainless/issues/1670
        */
      class GhostAnnotationPropagater extends tpd.TreeTraverser {
        def isCaseCopy(s: Symbol): Boolean = {
          (s `is` Method) && (s.owner `is` Case) && (s `is` Synthetic) && s.name == nme.copy
        }

        def isCaseApply(s: Symbol): Boolean = {
          // The apply method is to be found in the module class, so we need to check that its owner is indeed a ModuleClass
          (s `is` Method) && (s.owner `is` ModuleClass) && (s `is` Synthetic) && s.name == nme.apply && s.owner.companionClass.exists
        }

        /**
         * Synthetics introduced by typer for case classes won't propagate the @ghost annotation
         * to the copy method or for default arguments, leading to invalid accesses from non-ghost
         * code to ghost code. We fix it here by adding @ghost to these synthetics
         */
        private def propagateGhostAnnotation(m: tpd.MemberDef): Unit = {
          val sym = m.symbol
          lazy val isCopy = isCaseCopy(sym)
          lazy val isApply = isCaseApply(sym)


          if (isCopy || isApply) {
            val ownerSymbol = 
              if (isCopy) sym.owner
              // The apply method is in the module class; we get the actual case class using companionClass
              else sym.owner.companionClass
            val clsInfo = ownerSymbol.denot.asClass.classInfo
              
            val ctorFields = ctorFieldsOf(clsInfo)
            val params = m.asInstanceOf[tpd.DefDef].termParamss.flatten.map(_.symbol)
            for ((ctorField, param) <- ctorFields.zip(params) if ctorField.hasGhostAnnotation)
              param.addGhostAnnotation()
              
            // We also propagate the ghost annotation on the class to apply method
            if isApply && ownerSymbol.hasGhostAnnotation then
              sym.addGhostAnnotation()
          } else if (sym.isSetter && sym.hasGhostAnnotation) {
            // make the setter parameter ghost but the setter itself stays non-ghost. this allows it
            // to be called from non-ghost code and at the same time allows assigning ghost state via the ghost argument
            sym.removeGhostAnnotation()
            val param = m.asInstanceOf[tpd.DefDef].termParamss.flatten.head
            param.symbol.addGhostAnnotation()
          } else if (((sym `is` Module) || (sym `is` ModuleClass)) && sym.companionClass.hasGhostAnnotation) {
            sym.addGhostAnnotation()
            sym.moduleClass.addGhostAnnotation()
          }
        }

        override def traverse(tree: tpd.Tree)(using ctx: DottyContext): Unit = {
          val sym = tree.symbol
          tree match {
            case m: tpd.MemberDef  =>
              if ((m.symbol `is` Synthetic) || (m.symbol `is` Accessor) || (m.symbol `is` Artifact))
                propagateGhostAnnotation(m)
              traverseChildren(m)

            case UnApply(fun, _, args) if fun.symbol.name == nme.unapply && (fun.symbol `is` Synthetic) =>
              traverse(fun)

              // The pattern match variables need to add the ghost annotation from their case class ctor fields
              // We only do that for case classes synthesized unapply methods.

              val caseClassInfo = fun.symbol.denot.owner // The owner of the unapply method is the companion object
                .denot.companionClass.asClass // We need the class itself to get the case class ctor fields
                .classInfo
              val ctorFields = ctorFieldsOf(caseClassInfo)
              for ((param, arg) <- ctorFields.zip(args))
                if (param.hasGhostAnnotation) {
                  arg match {
                    case b@Bind(_, body) =>
                      b.symbol.addGhostAnnotation()
                      traverse(body)
                    case _ =>
                      traverse(arg)
                  }
                } else
                  traverse(arg)

            case _ =>
              traverseChildren(tree)
          }
        }
      }

      class GhostAnnotationChecker extends tpd.TreeTraverser {
        private var ghostContext: Boolean = false
        private var executedRefinementContext: Boolean = false

        def withinGhostContext[A](body: => A): A = {
          val old = ghostContext
          ghostContext = true
          val res = body
          ghostContext = old
          res
        }

        def withinExecutedRefinementContext[A](body: => A): A = {
          val old = executedRefinementContext
          executedRefinementContext = true
          val res = body
          executedRefinementContext = old
          res
        }

        // Note: we not have a isGhostDefaultGetter because Dotty does not generate getters for fields

        /**
         * Methods that should be considered as part of a ghost context, even though they are not
         * explicitly ghost. They are typically synthetic methods for case classes that are harmless
         * if they touch ghost code
         */
        private def effectivelyGhost(sym: Symbol): Boolean = {
          // copy$default$n are synthetic methods that simply return the n-th (starting from 1) constructor field
          def isCopyDefault = sym.name match {
            case DerivedName(nme.copy, kind) =>
              sym.name `is` NameKinds.DefaultGetterName
            case _ => false
          }
          def isProductAccessor = sym.name match {
            case nme._1 | nme._2 | nme._3 | nme._4 | nme._5 | nme._6 | nme._7 | nme._8 | nme._9 | nme._10 |
                nme._11 | nme._12 | nme._13 | nme._14 | nme._15 | nme._16 | nme._17 | nme._18 | nme._19 | nme._20 |
                nme._21 | nme._22 => true
            case _ => false
          }

          (sym `is` Synthetic) &&
          (
            (
              (sym.owner `is` CaseClass) &&
              (
                sym.name == nme.equals_ ||
                sym.name == nme.productElement ||
                sym.name == nme.hashCode_ ||
                isCopyDefault ||
                isProductAccessor
              )
            ) ||
            (
              (sym.owner.companionClass `is` CaseClass) &&
              sym.name == nme.unapply
            )
          )
        }

        private def symbolIndex(tree: tpd.Tree): Int = tree match {
          case Apply(fun, args) => symbolIndex(fun) + 1
          case _ => 0
        }

        override def traverse(tree: tpd.Tree)(using ctx: DottyContext): Unit = {
          val sym = tree.symbol
          tree match {
            // A ghost trait is not a type (see the GhostTraits phase)
            case Ident(_) | Select(_, _) if sym.isClass && sym.hasGhostAnnotation && (sym `is` Trait) =>
              reportError(tree.sourcePos, s"The ghost trait ${sym.name.show} can only be extended: it cannot be used as a type")

            case Ident(_) if sym.hasGhostAnnotation && !ghostContext =>
              reportError(tree.sourcePos, s"Cannot access a ghost symbol outside of a ghost context. [ ${tree.show} in ${ctx.owner} ]")

            case Select(qual, _) if sym.hasGhostAnnotation && !ghostContext =>
              reportError(tree.sourcePos, s"Cannot access a ghost symbol outside of a ghost context. [ ${tree.show} in ${ctx.owner} ]")
              traverseChildren(tree)

            // Do not even look inside the body of an @extern/@ignore/uninteresting-synthetic member:
            // this only gates whether we descend into *this definition's own* body, not references
            // to it from elsewhere (an `Apply`'s `.symbol` forwards to the callee, so applying this
            // check to every tree node -- rather than only here, at the definition itself -- would
            // also wrongly exempt call sites to an @extern member from ghost-context checking).
            // We have to skip only the body (and not the whole symbol like in Checker below) otherwise
            // an ignored function can be called from non-ghost code, which is not what we want. We just want to 
            // ignore the body
            case m: tpd.MemberDef if sym.exists && isIgnoredSymbol(sym) =>
               ()

            // Any class can extend a ghost trait: the trait only has ghost methods, and Stainless erases it
            // (see the GhostTraits phase)
            case tpl: tpd.Template =>
              tpl.parents.foreach { parent =>
                val cls = parent.tpe.classSymbol
                if (!(cls.hasGhostAnnotation && (cls `is` Trait))) traverse(parent)
              }
              traverse(tpl.constr)
              traverse(tpl.self)
              tpl.body.foreach(traverse)

            // Only a trait can be ghost
            case td: tpd.TypeDef if sym.isClass && sym.hasGhostAnnotation && !(sym `is` Trait) =>
              reportError(td.sourcePos, "Only a trait can be annotated with `@ghost`: ghost classes are not supported")

            case m: tpd.MemberDef  =>
              // We consider some synthetic methods values as being inside ghost
              // but don't auto-annotate as such because we don't want all code to be removed.
              // They are synthetic case class methods that are harmless if they see some ghost nulls.
              if (m.symbol.hasGhostAnnotation || effectivelyGhost(sym))
                withinGhostContext(traverseChildren(m))
              else
                traverseChildren(m)

            case f @ Apply(fun, args) if fun.symbol.hasGhostAnnotation =>
              traverse(fun)
              withinGhostContext(args foreach traverse)

            case f @ Apply(fun, args) =>
              val params = fun.symbol.denot.paramSymss
              val leadingTypeParams = params.exists(_.exists(_.isType))
              val termParams = if (leadingTypeParams) params.tail else params

              for ((param, arg) <- termParams(symbolIndex(fun)).zip(args))
                if (param.hasGhostAnnotation)
                  withinGhostContext(traverse(arg))
                else
                  traverse(arg)

            case Assign(lhs, rhs) =>
              if (lhs.symbol.hasGhostAnnotation)
                withinGhostContext(traverse(rhs))
              else
                traverseChildren(tree)
            
            // Qualified types (i.e., extracted as Refinement types in Stainless)
            // In patterns and isInstanceOf, the predicate is executed at runtime,
            // so ghost access is not allowed.
            // In other positions (parameter types, return types), predicates are ghost.
            case Annotated(tpt, annot) =>
              if (executedRefinementContext)
                traverse(annot)
              else
                withinGhostContext(traverse(annot))
              traverse(tpt)

            case cd: tpd.CaseDef =>
              withinExecutedRefinementContext(traverse(cd.pat))
              traverse(cd.guard)
              traverse(cd.body)

            // isInstanceOf[T]: the type argument's refinement predicate is executed at runtime
            case TypeApply(s @ Select(expr, _), targs) if s.symbol == defn.Any_isInstanceOf =>
              traverse(expr)
              targs.foreach(targ => withinExecutedRefinementContext(traverse(targ)))

            case _ =>
              traverseChildren(tree)
          }
        }
      }
    }


  private val ExternAnnotation = getClassIfDefinedOrNone("stainless.annotation.extern")
  private val IgnoreAnnotation = getClassIfDefinedOrNone("stainless.annotation.ignore")
  private val ScalaEnsuringMethod = requiredMethod("scala.Predef.Ensuring")

  def isIgnoredSymbol(sym: Symbol, additionalCases: Boolean = false): Boolean = {
    val isExtern = ExternAnnotation.exists(sym.hasAnnotation)
    val isIgnore = IgnoreAnnotation.exists(sym.hasAnnotation)
    // * If it's a synthetic symbol, we will still visit if it is either:
    //    -the scala Ensuring method (that creates the Ensuring class), which for some reasons is synthetic (though StaticChecks.Ensuring is not for instance)
    //    -an anonymous function
    //    -an anonymous class
    // * We furthermore ignore ClassTag[T].apply() that appear for Array operations, which we can still extract.
    isExtern || isIgnore || ((sym `is` Synthetic) && (sym ne ScalaEnsuringMethod) && !sym.isAnonymousFunction && !sym.isAnonymousClass) ||
      (sym.owner eq defn.ClassTagModule_apply)
      || additionalCases
  }

  class Checker extends tpd.TreeTraverser {
    private val StainlessLangPackage = getClassIfDefinedOrNone("stainless.lang.package$")
    private val InternallyMutableAnnotation = getClassIfDefinedOrNone("stainless.annotation.internallyMutable")
    private val StainlessOld = StainlessLangPackage.map(_.info.decl(Names.termName("old")).symbol)

    private val BigInt_ApplyMethods =
      (StainlessLangPackage.map(_.info.decl(Names.termName("BigInt")).info.decl(nme.apply).alternatives).getOrElse(Nil)
      ++ Symbols.requiredModule("scala.math.BigInt").info.decl(nme.apply).alternatives).toOrderedSet

    private val RequireMethods =
      defn.ScalaPredefModule.info.decl(Names.termName("require")).alternatives.toOrderedSet
        ++ getModuleIfDefinedOrNone("stainless.lang.StaticChecks").map(_.info.decl(Names.termName("require")).alternatives.toOrderedSet).getOrElse(OrderedSet.empty)

    private val stainlessReplacement = MutableOrderedMap(
      defn.ListClass -> "stainless.collection.List",
      defn.NilModule.moduleClass -> "stainless.collection.Nil",
      defn.OptionClass -> "stainless.lang.Option",
      Symbols.requiredClass("scala.util.Either") -> "stainless.lang.Either",
      defn.ScalaPackageClass.info.decl(Names.termName("Nil")) -> "stainless.collection.Nil",
      Symbols.requiredClass("scala.collection.Map") -> "stainless.lang.Map",
      Symbols.requiredClass("scala.collection.immutable.Map") -> "stainless.lang.Map",
      Symbols.requiredClass("scala.collection.Set") -> "stainless.lang.Set",
      Symbols.requiredClass("scala.collection.immutable.Set") -> "stainless.lang.Set",
      Symbols.requiredClass("scala.runtime.RichFloat") -> "stainless.lang.WrappedFloat",
      Symbols.requiredClass("scala.runtime.RichDouble") -> "stainless.lang.WrappedDouble",
      Symbols.requiredClass("java.lang.Float") -> "stainless.lang.WrappedFloat",
      Symbols.requiredClass("java.lang.Double") -> "stainless.lang.WrappedDouble",
    )

    // Types that may show up due to inference that will later cause a missing dependency error
    // should we not report an error before.
    private val unsupportedTypes: Set[Symbol] = OrderedSet(
      defn.EnumClass,
      defn.SerializableClass,
      defn.ProductClass,
      defn.Mirror_ProductClass,
      defn.Mirror_SumClass,
      defn.Mirror_SingletonClass,
      defn.MatchableClass,
    )

    // method println is overloaded, so we need to add all overloads to our map
    addOverloadsToMap(defn.ScalaPredefModule.info.decl(Names.termName("println")), "stainless.io.StdOut.println")

    private def addOverloadsToMap(denot: Denotation, replacement: String): Unit =
      denot.alternatives.foreach(a => stainlessReplacement += a.symbol -> replacement)

    private def checkType(tree: tpd.Tree, tpe: Type): Unit = {
      object Errors {
        def empty: Errors = Errors(OrderedSet.empty, OrderedSet.empty)
      }
      case class Errors(libRepls: Set[(Symbol, String)], unsupported: Set[Type]) {
        def addReplacement(ts: (Symbol, String)): Errors = copy(libRepls = libRepls + ts)
        def addUnsupported(t: Type): Errors = copy(unsupported = unsupported + t)
      }
      val tyAcc = new TypeAccumulator[Errors] {
        override def apply(acc: Errors, tp: Type): Errors = {
          tp match {
            case SuperType(_, _) =>
              // We do not traverse SuperType as it contains all hierarchy,
              // including traits such as Product, etc. we do not support.
              return acc

            case ot: OrType =>
              // The extraction replace OrType with their join, so we do the same here to catch potential "Matchable" types
              return apply(acc, ot.join)

            // The extraction explicitly ignore Product and Serializable when they appear in AndType, we do the same here
            case AndType(tp, prod) if prod.typeSymbol == defn.ProductClass => return apply(acc, tp)
            case AndType(prod, tp) if prod.typeSymbol == defn.ProductClass => return apply(acc, tp)
            case AndType(tp, prod) if defn.isProductClass(prod.typeSymbol) => return apply(acc, tp)
            case AndType(prod, tp) if defn.isProductClass(prod.typeSymbol) => return apply(acc, tp)
            case AndType(tp, ser) if ser.typeSymbol == defn.SerializableClass => return apply(acc, tp)
            case AndType(ser, tp) if ser.typeSymbol == defn.SerializableClass => return apply(acc, tp)

            case _ => ()
          }

          val newAcc = {
            val tpSym = tp.typeSymbol
            if (stainlessReplacement.contains(tpSym))
              acc.addReplacement(tpSym -> stainlessReplacement(tpSym))
            else if (unsupportedTypes.contains(tpSym))
              acc.addUnsupported(tp)
            else acc
          }
          foldOver(newAcc, tp)
        }
      }

      val errs = tyAcc(Errors.empty, tpe)
      for ((sym, replacement) <- errs.libRepls) {
        reportError(tree.sourcePos, s"Scala API `${sym.fullName.show}` is not directly supported, please use `$replacement` instead.")
      }

      // Returns true if `needle` is in `hay` where the OrType in `needle` are replaced with their join, and return the transformed `needle` as well
      def contains(hay: Type, needle: Type): (Boolean, Type) = {
        var found = false
        val tm = new TypeMap() {
          override def apply(tp: Type): Type = {
            if (tp eq needle) {
              found = true
              tp
            } else {
              tp match {
                case ot: OrType => apply(ot.join)
                case AndType(tp, prod) if prod.typeSymbol == defn.ProductClass => apply(tp)
                case AndType(prod, tp) if prod.typeSymbol == defn.ProductClass => apply(tp)
                case AndType(tp, prod) if defn.isProductClass(prod.typeSymbol) => apply(tp)
                case AndType(prod, tp) if defn.isProductClass(prod.typeSymbol) => apply(tp)
                case AndType(tp, ser) if ser.typeSymbol == defn.SerializableClass => apply(tp)
                case AndType(ser, tp) if ser.typeSymbol == defn.SerializableClass => apply(tp)
                case _ => mapOver(tp)
              }
            }
          }
        }
        val widened = tm(hay)
        (found, widened)
      }

      def sourceOfType(tree: tpd.Tree, tp: Type): Unit = {
        tree match {
          case dd: tpd.DefDef =>
            dd.tpt match {
              case inf: tpd.InferredTypeTree =>
                val (contained, widened) = contains(inf.tpe, tp)
                if (contained) {
                  reportError(inf.sourcePos, s"Hint: the inferred return type of ${dd.name.show} is `${inf.tpe.show}`, and is widened to ${widened.show}")
                  sourceOfType(dd.rhs, tp)
                }
              case _ => ()
            }
          case bl: tpd.Block => sourceOfType(bl.expr, tp)
          case vd: tpd.ValDef =>
            vd.tpt match {
              case inf: tpd.InferredTypeTree =>
                val (contained, widened) = contains(inf.tpe, tp)
                if (contained) {
                  reportError(inf.sourcePos, s"Hint: the inferred type of ${vd.name.show} is `${inf.tpe.show}`, and is widened to ${widened.show}")
                  sourceOfType(vd.rhs, tp)
                }
              case _ => ()
            }
          case ite: tpd.If =>
            def branches(ite: tpd.If): Seq[tpd.Tree] = {
              Seq(ite.thenp) ++ (ite.elsep match {
                case ite2: tpd.If => branches(ite2)
                case t => Seq(t)
              })
            }
            val (contained, widened) = contains(ite.tpe, tp)
            if (contained) {
              reportError(ite.sourcePos, s"Hint: the type of this if expression is ${ite.tpe.show} and is widened to `${widened.show}`")
              val brchs = branches(ite)
              for (branch <- brchs) {
                reportError(branch.sourcePos, s"Hint: this branch type is `${branch.tpe.widenTermRefExpr.widenSingleton.show}`")
              }
            }
          case mtch: tpd.Match =>
            val (contained, widened) = contains(mtch.tpe, tp)
            if (contained) {
              reportError(mtch.sourcePos, s"Hint: the type of this match expression is ${mtch.tpe.show} and is widened to `${widened.show}`")
              for (branch <- mtch.cases) {
                reportError(branch.sourcePos, s"Hint: this case type is `${branch.tpe.widenTermRefExpr.widenSingleton.show}`")
              }
            }
          case _ => ()
        }
      }

      for (tp <- errs.unsupported) {
        reportError(tree.sourcePos, s"Type `${tp.show}` is unsupported")
        sourceOfType(tree, tp)
      }
    }

    private var classBody = false
    def inClassBody[T](f: => T): T = {
      val old = classBody
      classBody = true
      val res = f
      classBody = old
      res
    }

    private def checkTypeTest(tree: tpd.Tree, from: Type, to: Type)(using DottyContext): Unit = {
      val why = TypeTestsCasts.whyUncheckable(from, to, tree.span, trustTypeApplication = false)
      if (why.nonEmpty)
        reportError(tree.sourcePos, s"The type test for ${to.show} cannot be checked at runtime because $why.")
    }

    /** Reports the type tests of `pat`, which matches values of type `scrutinee`, that the JVM can't check. */
    private def checkPatternTypeTests(pat: tpd.Tree, scrutinee: Type)(using ctx: DottyContext): Unit = pat match {
      case Typed(inner, tpt) =>
        checkTypeTest(pat, scrutinee, tpt.tpe)
        checkPatternTypeTests(inner, tpt.tpe)
      case Bind(_, body) => checkPatternTypeTests(body, scrutinee)
      case Alternative(pats) => pats.foreach(checkPatternTypeTests(_, scrutinee))
      case UnApply(fun, _, pats) =>
        // the types of the values that the subpatterns match: the fields of a case class, or what an
        // extractor returns in an `Option`
        val result = fun.tpe.widen.finalResultType
        val fields = typer.Applications.productSelectorTypes(result, pat.srcPos)
        val optionArgs = result.baseType(defn.OptionClass) match {
          case AppliedType(_, List(arg)) =>
            if (pats.size == 1) List(arg) else typer.Applications.productSelectorTypes(arg, pat.srcPos)
          case _ => Nil
        }
        val types = if (fields.size == pats.size) fields else if (optionArgs.size == pats.size) optionArgs else Nil
        // a subpattern whose scrutinee type is unknown is checked against its own type, which skips its test
        for ((p, i) <- pats.zipWithIndex) checkPatternTypeTests(p, types.lift(i).getOrElse(p.tpe.widen))
      case _ => ()
    }

    override def traverse(tree: tpd.Tree)(using ctx: DottyContext): Unit = {
      val sym = tree.symbol
      if (sym.exists) {
        // exit early if it's a subtree we shouldn't validate
        if (skipTraversal(sym)) {
          return
        }

        // Ignore class constructors because they duplicate param accessors (fields) which we already check
        // or skip if they are annotated with @extern.
        if (!sym.isConstructor) {
          // Widening TermRef allows to check for method type parameter, ValDef type, etc.
          // But do we not check type for ident, otherwise we will report each occurrence of the variable as erroneous
          // which will rapidly overwhelm the console.
          tree match {
            case _: tpd.Ident => return // Nothing to check further, so we return
            case Typed(_: tpd.Ident, _) =>
              // To avoid traversing the type tree which will result in reporting unsupported type again
              return
            case _ =>
              checkType(tree, tree.tpe.widenTermRefExpr)
          }
        }
      }

      // `@internallyMutable` may only annotate constructor fields of a class (whether they are private is
      // checked during extraction). Constructor parameters themselves are not traversed here.
      tree match {
        case md: tpd.MemberDef if sym.exists && InternallyMutableAnnotation.exists(sym.hasAnnotation) && !(sym `is` ParamAccessor) =>
          reportError(tree.sourcePos, "@internallyMutable can only annotate constructor fields of a class")
        case _ => ()
      }

      tree match {
        case cd @ ExClassDef() =>
          val isSupported =
            sym.isClass ||
            (sym `is` Implicit) ||
            sym.isAnnotation

          if (!isSupported) {
            reportError(tree.sourcePos, "Only abstract classes, case classes, anonymous classes, and objects are allowed in Stainless.")
          }

          // Stainless compares the values of case classes and case objects structurally, in `==`, in patterns and
          // in the solver: only the other classes can define their equality. This is checked here and not on the
          // method, which is not traversed when it is `@extern`
          if (sym `is` Case)
            sym.info.decls.filter(isUserEquals).foreach { equals =>
              reportError(equals.sourcePos, "A case class cannot override `equals`: Stainless compares its values structurally (only a class that is not a case class can override it)")
            }

          // A case class inherits the `equals` that one of its parents overrides: Scala does not generate one then.
          // `stainless.lang.Quotient` is the exception: its classes are quotient sorts, whose equality is `eqv`
          if (sym `is` Case)
            sym.asClass.baseClasses.tail
              .filterNot(_.fullName.toString == "stainless.lang.Quotient")
              .find(_.info.decls.exists(isUserEquals)).foreach { parent =>
              reportError(sym.sourcePos, s"A case class cannot extend `${parent.name.show}`, which overrides `equals`: Stainless compares the values of case classes structurally (only a class that is not a case class can inherit it)")
            }

          val template = cd.rhs.asInstanceOf[tpd.Template]
          checkTemplateStatements(template, isObject = false)
          traverse(template.constr)
          template.body.foreach {
            case nested @ ExClassDef() if sym `is` ModuleClass =>
              reportError(nested.sourcePos, "Classes cannot be defined within case objects")
            case nested @ ExClassDef() if !sym.owner.isClass =>
              reportError(nested.sourcePos, "Classes cannot be defined within local classes")
            case nested @ ExClassDef() if sym `is` Case =>
              // Case classes compare structurally, while outer instances are compared by reference
              reportError(nested.sourcePos, "Classes cannot be defined within case classes")
            // Member objects (see `stainless.extraction.xlang.MemberClasses`), case objects are matched as classes above
            case nested @ ExObjectDef() if !(nested.symbol `is` Synthetic) =>
              if (sym `is` ModuleClass)
                reportError(nested.sourcePos, "Objects cannot be defined within case objects")
              else if (!sym.owner.isClass)
                reportError(nested.sourcePos, "Objects cannot be defined within local classes")
              else if (sym `is` Case)
                reportError(nested.sourcePos, "Objects cannot be defined within case classes")
              else
                traverse(nested)
            case tr => traverse(tr)
          }

        case dd @ DefDef(_, _, _, _) if sym.isConstructor =>
          if (!dd.rhs.isEmpty)
            reportError(tree.sourcePos, "Auxiliary constructors are not allowed in Stainless.")
          val nonIgnoredParameterLists = dd.termParamss.filter(termParams => termParams.exists(vdef => !isIgnoredParameterType(vdef.tpe)))
          if (nonIgnoredParameterLists.size > 1)
              reportError(tree.sourcePos, "Multi-clauses classes are not allowed in Stainless.")
          if (dd.termParamss.flatten.filter(vdef => !isIgnoredParameterType(vdef.tpe)).nonEmpty && (sym.owner `isOneOf` AbstractOrTrait))
            reportError(tree.sourcePos, "Abstract class and trait constructor parameters are not allowed in Stainless.")
          traverse(dd.rhs)

        case dd @ DefDef(_, _, _, _) =>
          for (param <- dd.termParamss.flatten if InternallyMutableAnnotation.exists(param.symbol.hasAnnotation))
            reportError(param.sourcePos, "@internallyMutable can only annotate constructor fields of a class")
          // recur only inside `dd.rhs`, as parameter/type parameters have been checked already in `checkType`
          traverse(dd.rhs)

        case vd @ ValDef(_, _, _) if sym.exists && sym.owner.isClass && !(sym.owner `isOneOf` AbstractOrTrait) && (sym `is` Mutable) && !sym.isOneOf(CaseAccessor | ParamAccessor) =>
          reportError(tree.sourcePos, "Variables are only allowed within functions and as constructor parameters in Stainless.")

        case Apply(fun, List(arg)) if StainlessOld.contains(sym) =>
          arg match {
            case This(_) => ()
            case t if t.symbol.isTerm && (t.symbol `is` Mutable) && !(t.symbol `is` Method) => ()
            case t =>
              reportError(t.sourcePos, s"Stainless `old` is only defined on `this` and variables.")
          }
          traverseChildren(tree)

        // A type test that the JVM cannot do, on a type parameter or on the type arguments of a class, is erased:
        // its result at runtime is not the one Stainless reasons about. These are the tests scalac warns about.
        case TypeApply(Select(expr, _), List(tpt)) if sym == defn.Any_isInstanceOf =>
          checkTypeTest(tree, expr.tpe, tpt.tpe)
          traverseChildren(tree)

        // The same holds of the type tests of patterns, which scalac also warns about
        case Match(selector, cases) =>
          for (cd <- cases) checkPatternTypeTests(cd.pat, selector.tpe.widen)
          traverseChildren(tree)

        case Apply(fun, args) if BigInt_ApplyMethods(sym) =>
          // `BigInt(_)` accepts a literal, or an `Int`/`Long` (a bitvector-to-integer conversion).
          def okArg(a: tpd.Tree): Boolean = a.isInstanceOf[tpd.Literal] || hasIntOrLongType(a)
          if (args.size != 1 || !okArg(args.head))
            reportError(args.head.sourcePos, "Only literal, Int or Long arguments are allowed for BigInt.")
          traverseChildren(tree)

        case ExCall(Some(s @ Select(Super(_, _), _)), _, _, _) =>
          if ((s.symbol `is` Abstract) && !s.symbol.isConstructor)
            reportError(tree.sourcePos, "Cannot issue a super call to an abstract method.")
          traverseChildren(tree)

        case Apply(ex, Seq(arg)) if ex.symbol == defn.throwMethod =>
          if (!isStainlessException(arg.tpe))
            reportError(arg.sourcePos, "Only subclasses of stainless.lang.Exception, or of the Java exceptions that Stainless supports, can be thrown in Stainless")
          traverseChildren(tree)

        case Try(_, cases, _) =>
          for (cd <- cases) cd.pat match {
            case Ident(nme.WILDCARD) => ()
            case pat if !isStainlessException(pat.tpe) =>
              reportError(pat.sourcePos, "Only subclasses of stainless.lang.Exception, or of the Java exceptions that Stainless supports, can be caught in Stainless")
            case _ => ()
          }
          traverseChildren(tree)

        case Apply(fun, args) =>
          if (stainlessReplacement.contains(sym))
            reportError(tree.sourcePos, s"Scala API ($sym) no longer extracted, please use ${stainlessReplacement(sym)}")
          if (defn.ObjectMethods.contains(sym)) {
            val hint = if (sym.name == nme.equals_) " (use `==` instead)" else ""
            reportError(tree.sourcePos, s"Method ${sym.name} on Object is not supported$hint")
          }
          traverseChildren(tree)

        case tpl @ Template(_, _, _, _) =>
          checkTemplateStatements(tpl, isObject = ctx.owner `is` ModuleClass)
          traverse(tpl.constr)
          // We do not visit parents, as they will contain reference to synthetic classes such as Product, Serializable, etc.
          traverse(tpl.self)
          traverse(tpl.body)

        case _ =>
          traverseChildren(tree)
      }
    }

    /** Reports the statements of the body of a class, trait or object: they are not extracted, so they
      * would otherwise be silently dropped, together with the assertions they may contain. A `require`
      * is a class invariant, but it is not allowed inside objects.
      */
    private def checkTemplateStatements(tpl: tpd.Template, isObject: Boolean)(using DottyContext): Unit =
      for (t <- tpl.body if !(t.isDef || t.isType || t.isEmpty || t.isInstanceOf[tpd.Import] || t.isInstanceOf[tpd.Export])) {
        if (!RequireMethods(t.symbol))
          reportError(t.sourcePos, "Only definitions are allowed inside class bodies.")
        else if (isObject)
          reportError(t.sourcePos, "`require` is not allowed inside object bodies.")
      }

    private def skipTraversal(sym: Symbol): Boolean = {
      isIgnoredSymbol(sym)
    }
  }
}
