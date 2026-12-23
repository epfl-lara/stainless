/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package frontends.dotc

import inox.collections.*


import dotty.tools.dotc.*
import ast.tpd
import ast.untpd
import ast.TreeTypeMap
import inlines.Inliner.OpaqueProxy
import ast.Trees.*
import core.Contexts
import core.Contexts.Context as DottyContext
import core.Names.*
import core.StdNames.*
import core.Symbols.*
import core.Types.*
import core.Flags.*
import core.Constants.*
import core.NameKinds
import core.NameOps.*
import util.{NoSourcePosition, SourcePosition}
import stainless.ast.SymbolIdentifier
import extraction.xlang.trees as xt
import Utils.*

import scala.collection.mutable.Map as MutableMap
import scala.language.implicitConversions

class CodeExtraction(inoxCtx: inox.Context,
                     symbolMapping: SymbolMapping,
                     exportedSymsMapping: ExportedSymbolsMapping)
                    (using override val dottyCtx: DottyContext)
  extends ASTExtractors {

  import AuxiliaryExtractors._
  import ExpressionExtractors._
  import StructuralExtractors._

  val reporter = inoxCtx.reporter

  given givenDebugSection: inox.DebugSection = frontend.DebugSectionExtraction

  private def getIdentifier(sym: Symbol): SymbolIdentifier = {
    symbolMapping.fetch(sym, SymbolMapping.FetchingMode.Plain)
  }

  private def getFieldAccessorIdentifier(sym: Symbol): SymbolIdentifier = {
    symbolMapping.fetch(sym, SymbolMapping.FetchingMode.FieldAccessor)
  }

  private def getEnumTypeIdentifier(sym: Symbol): SymbolIdentifier = {
    symbolMapping.fetch(sym, SymbolMapping.FetchingMode.EnumType)
  }

  private def annotationsOf(sym: Symbol, ignoreOwner: Boolean = false): Seq[xt.Flag] = {
    getAnnotations(sym, ignoreOwner = ignoreOwner)
      .filter { case (name, _) => !name.startsWith("isabelle") }
      .map { case (name, args) =>
        xt.extractFlag(name, args.map(extractTree(_)(using DefContext())))
    }
  }

  /** Whether the definition is not extracted at all: it is `@ignore`, and not kept for GenC with `@gencVisible`
    * (see [[xt.GencVisible]]), in which case it is extracted as any other definition, whether GenC runs or not, and
    * removed for verification only (see [[extraction.xlang.GencVisibleDefinitions]]). */
  private def isIgnoredDefinition(sym: Symbol): Boolean = {
    val flags = annotationsOf(sym)
    flags.contains(xt.Ignore) && !flags.contains(xt.GencVisible)
  }

  def outOfSubsetError(pos: inox.utils.Position, msg: String): Nothing =
    throw frontend.UnsupportedCodeException(pos, msg)

  def outOfSubsetError(pos: SourcePosition, msg: String): Nothing =
    throw frontend.UnsupportedCodeException(dottyPosToInoxPos(pos), msg)

  def outOfSubsetError(t: tpd.Tree, msg: String): Nothing = outOfSubsetError(t.sourcePos, msg)

  def skolemError(pos: SourcePosition): Nothing =
    outOfSubsetError(
      pos,
      s"""|Skolems are not supported in Stainless.
          |For a workaround:
          | - rewrite code to ANF,
          | - add an explicit type annotation (to avoid type inference).
          |""".stripMargin
    )

  private case class DefContext(
    tparams: OrderedMap[Symbol, xt.TypeParameter] = OrderedMap(),
    vars: Map[Symbol, () => xt.Expr] = OrderedMap(),
    mutableVars: Map[Symbol, () => xt.Variable] = OrderedMap(),
    localFuns: Map[Symbol, (Identifier, Seq[xt.TypeParameterDef], xt.FunctionType)] = OrderedMap(),
    localClasses: Map[Identifier, xt.LocalClassDef] = OrderedMap(),
    depParams: Map[TermName, xt.ValDef] = OrderedMap(),
    isExtern: Boolean = false,
    resolveTypes: Boolean = false,
    wrappingArithmetic: Boolean = false,
  ) {
    def union(that: DefContext) = {
      copy(
        this.tparams ++ that.tparams,
        this.vars ++ that.vars,
        this.mutableVars ++ that.mutableVars,
        this.localFuns ++ that.localFuns,
        this.localClasses ++ that.localClasses,
        this.depParams ++ that.depParams,
        this.isExtern || that.isExtern,
        this.resolveTypes || that.resolveTypes,
        this.wrappingArithmetic || that.wrappingArithmetic,
      )
    }

    def isVariable(s: Symbol) = (vars contains s) || (mutableVars contains s)

    def withNewTypeParams(ntparams: Iterable[(Symbol, xt.TypeParameter)]) = {
      copy(tparams = tparams ++ ntparams)
    }

    def withNewTypeParam(tparam: (Symbol, xt.TypeParameter)) = {
      copy(tparams = tparams + tparam)
    }

    def withNewVars(nvars: Iterable[(Symbol, () => xt.Expr)]) = {
      copy(vars = vars ++ nvars)
    }

    def withNewVar(nvar: (Symbol, () => xt.Expr)) = {
      copy(vars = vars + nvar)
    }

    def withNewMutableVar(nvar: (Symbol, () => xt.Variable)) = {
      copy(mutableVars = mutableVars + nvar)
    }

    def withNewMutableVars(nvars: Iterable[(Symbol, () => xt.Variable)]) = {
      copy(mutableVars = mutableVars ++ nvars)
    }

    def withLocalFun(sym: Symbol, id: Identifier, tparams: Seq[xt.TypeParameterDef], tpe: xt.FunctionType) = {
      copy(localFuns = this.localFuns + (sym -> ((id, tparams, tpe))))
    }

    def withLocalClass(lcd: xt.LocalClassDef) = {
      copy(localClasses = this.localClasses + (lcd.id -> lcd))
    }

    def withDepParams(dps: Iterable[(TermName, xt.ValDef)]) = {
      copy(depParams = depParams ++ dps)
    }

    def setResolveTypes(resolveTypes: Boolean) = {
      copy(resolveTypes = resolveTypes)
    }

    def setWrappingArithmetic(wrappingArithmetic: Boolean) = {
      copy(wrappingArithmetic = wrappingArithmetic)
    }

    def withExtern(extern: Boolean) = {
      copy(isExtern = isExtern || extern)
    }
  }

  // This one never fails, on error, it returns Untyped
  private def stainlessType(tpt: Type)(using DefContext, SourcePosition): xt.Type = {
    try {
      extractType(tpt)
    } catch {
      case e: frontend.UnsupportedCodeException =>
        reporter.debug(e.pos, "[ignored] " + e.getMessage, e)
        xt.Untyped
    }
  }

  private def extractImports(i: tpd.Import): Seq[xt.Import] = {
    def selectorChain(t: tpd.Tree): Seq[String] = t match {
      case Select(t2, name) => selectorChain(t2) :+ name.toString
      case Ident(name) => Seq(name.toString)
      case tpd.EmptyTree => Seq.empty
      case _ => outOfSubsetError(t, "Unexpected import selector: " + t)
    }

    val prefix = selectorChain(i.expr)
    val imports = i.selectors.map { impSel => prefix :+ impSel.imported.name.toString }

    imports.map {
      case path :+ "_" => xt.Import(path, true)
      case p => xt.Import(p, false)
    }
  }

  def extractRef(t: tpd.RefTree): Identifier = {
    def rec(t: tpd.Tree): Seq[String] = t match {
      case Select(t2, name) => rec(t2) :+ name.toString
      case Ident(name) => Seq(name.toString)
      case tpd.EmptyTree => Seq.empty
      case _ => outOfSubsetError(t, "Unexpected selector " + t)
    }

    val refs = (rec(t.qualifier) :+ t.name.toString).filter(_ != "<empty>")
    FreshIdentifier(refs.mkString("$"))
  }

  // Detects compiler-synthetic accessors whose return type is `Array[T]`
  // (e.g. the `$values: Array[T]` accessor generated for Scala enums). Such
  // accessors cannot be safely extracted as fields, so we drop them from the
  // symbol table and reject any references to them. If a synthetic accessor
  // returning some other mutable type (e.g. `MutableMap`, `Cell`, a `@mutable`
  // class) ever surfaces here, this should be extended (and renamed).
  private def isSyntheticArrayAccessor(sym: Symbol): Boolean = {
    def hasArrayReturnType(tpe: Type): Boolean = tpe.dealias match {
      case AppliedType(tr, _) if isArrayClassSym(tr.typeSymbol) => true
      case _ => false
    }
    (sym `is` Synthetic) && !canExtractSynthetic(sym) && hasArrayReturnType(sym.info.resultType)
  }

  def extractStatic(stats: List[tpd.Tree]): (
    Seq[xt.Import],
    Seq[Identifier],
    Seq[Identifier],
    Seq[Identifier],
    Seq[xt.ModuleDef],
    Seq[xt.ClassDef],
    Seq[xt.FunDef],
    Seq[xt.TypeDef]
  ) = {
    given dctx: DefContext = DefContext()
    val classDefs = stats.collect {
      case cd@ExClassDef() => cd
    }
    // Classes may also have corresponding ValDefs or DefDef for which the annotations are not propagated
    // For instance, if we consider:
    //
    //  @ignore
    //  implicit class WhileDecorations(val u: Unit) { /* ... */ }
    //
    // Then, Dotty translates the original AST into:
    //
    //  @ignore
    //  class WhileDecorations(val u: Unit) { /* ... */ }
    //  // Note: the @ignore is not propagated
    //  def WhileDecorations(u: Unit): WhileDecorations = new WhileDecorations(u)
    //
    // So we need to add these annotations by ourselves.

    val extraFlags = classDefs.map(td => td.symbol.name.toTermName -> annotationsOf(td.symbol)).toOrderedMap.withDefaultValue(Seq.empty)
    val ignoredClasses = extraFlags.filter(_._2.contains(xt.Ignore)).map(_._1).toOrderedSet

    var imports   : Seq[xt.Import]    = Seq.empty
    var classes   : Seq[Identifier]   = Seq.empty
    var functions : Seq[Identifier]   = Seq.empty
    var typeDefs  : Seq[Identifier]   = Seq.empty
    var subs      : Seq[xt.ModuleDef] = Seq.empty

    var allClasses   : Seq[xt.ClassDef] = Seq.empty
    var allFunctions : Seq[xt.FunDef]   = Seq.empty
    var allTypeDefs  : Seq[xt.TypeDef]  = Seq.empty

    // We first process all non-objects definitions before proceeding with the objects.
    // It is needed for the extraction of default arguments of classes.
    // If we have a case class such as:
    //
    //    case class Hello(x: Int = 123)
    //
    // Then Dotty transforms this source program into something like:
    //
    //   case class Hello(x: Int) { /* ... */ }
    //   class Hello$ {  // synthetized companion module
    //      def <init>$default$1: Int = 123
    //      // ...
    //   }
    //
    // The extraction process will take care of extracting <init>$default$1 but we would like to annotate that function
    // to be a default argument for Hello. To this end, we must first have extracted the Hello class before appropriately
    // annotating that function with @paramInit(Hello).
    val orderedStats = {
      val (others, objs) = stats.partition {
        case ExPlainObjectDef() => false
        case _ => true
      }
      others ++ objs
    }

    for (d <- orderedStats) d match {
      case tpd.EmptyTree =>
        // ignore

      case t if isIgnoredDefinition(t.symbol) =>
        // ignore

      case vd@ExFancyObjectCreation(sym, tpe) =>
        // val ct = extractType(tpe)(using dctx, NoSourcePosition) match {
        //   case ct: xt.ClassType => ct
        //   case t => outOfSubsetError(vd, "Unexpected type")
        // }
        // val fd = new xt.FunDef(
        //   getIdentifier(sym),
        //   Seq.empty,
        //   Seq.empty,
        //   ct,
        //   xt.ClassConstructor(ct, Seq.empty),
        //   annotationsOf(sym)
        // )
        // functions :+= fd.id
        // allFunctions :+= fd
        outOfSubsetError(vd, "Fancy objects are not supported, use a case object instead!")

      case ExPlainObjectCreation() =>
        // Ignore, because plain objects are eliminated (their content is hoisted).
        ()

      case vd@ExSimpleEnumValue(sym, tpe) =>
        // If we consider the None variant of the enum Option example,
        // `tpe` would be Option[Nothing], because val None is typed as Option[Nothing]
        // This is what we want for the parent, because None extends Option[Nothing]
        val parent = extractType(tpe)(using dctx, NoSourcePosition) match {
          case ct: xt.ClassType => ct
          case t => outOfSubsetError(vd, "Unexpected type")
        }
        val flags = annotationsOf(sym)
        // We create a class to represent the variant.
        // We also create a function to create that variant.
        // However, we need two distinct Stainless identifier (one for the variant type, and one for the function),
        // but we only have at our hand one Dotty Symbol.
        // To map the Dotty symbol used for the class type, we use getEnumTypeIdentifier(sym)
        // The function that creates the variant uses getIdentifier(sym), so whenever we see a variant used as a value,
        // that value is extracted into the function call to create the variant.
        val xcd = new xt.ClassDef(
          getEnumTypeIdentifier(sym),
          Seq.empty,
          Seq(parent),
          Seq.empty,
          flags
        ).setPos(sym.sourcePos)
        val cdType = xt.ClassType(xcd.id, Seq.empty)
        val fd = new xt.FunDef(
          getIdentifier(sym),
          Seq.empty,
          Seq.empty,
          cdType,
          xt.ClassConstructor(cdType, Seq.empty),
          flags
        )
        classes :+= xcd.id
        allClasses :+= xcd
        functions :+= fd.id
        allFunctions :+= fd

      case DefDef(nme, _, _, _) if ignoredClasses.contains(nme) =>
        // ignore

      case t @ ExSymbol("stainless", "annotation", "ignore") if t.isInstanceOf[tpd.TypeDef] =>
        // Don't extract the `ignore` annotation class
        // It would be ironic to ignore the @ignore-annotated definitions, but not itself.

      case i @ Import(_, _) =>
        imports ++= extractImports(i)

      case pd @ PackageDef(ref, stats) =>
        val (imports, classes, functions, typeDefs, modules, newClasses, newFunctions, newTypeDefs) = extractStatic(stats)
        subs :+= xt.ModuleDef(extractRef(ref), imports, classes, functions, typeDefs, modules)
        allClasses ++= newClasses
        allFunctions ++= newFunctions
        allTypeDefs ++= newTypeDefs

      case td @ ExPlainObjectDef() =>
        val (obj, newClasses, newFunctions0, newTypeDefs) = extractObject(td)
        subs :+= obj
        allClasses ++= newClasses

        // Handling of default arguments (those of member classes are methods of their companion, see `extractClass`)
        val newFunctions = newFunctions0.flatMap { fd =>
          if (fd.id.name.startsWith("<init>$default$") &&
            !fd.flags.exists(_.isInstanceOf[xt.ClassParamInit]) &&
            !fd.flags.exists(_.isInstanceOf[xt.IsMethodOf])) {
            val correspondingClassName = td.name.toTermName.underlying.toString
            val cdOpt = allClasses.find(_.id.name == correspondingClassName)
            // We may not find the corresponding class. This can happen for @ignored classes having default argument
            // (their <init>$default functions however have not an explicit @ignore annotation, so we remove them manually by returning None here)
            // The default arguments of library classes are part of the library as well
            cdOpt.map { cd =>
              val libraryFlags = cd.flags.filter(f => f.name == "library" && !fd.flags.contains(f))
              fd.copy(flags = (xt.ClassParamInit(cd.id) +: fd.flags) ++ libraryFlags).setPos(fd)
            }
          } else {
            Some(fd)
          }
        }
        allFunctions ++= newFunctions
        allTypeDefs ++= newTypeDefs

      case td @ (ExClassDef() | ExFancyObjectDef()) =>
        val (xcd, newFunctions, newTypeDefs, memberClasses) = extractClass(td)
        classes ++= xcd.id +: memberClasses.map(_.id)
        allClasses ++= xcd +: memberClasses
        allFunctions ++= newFunctions
        allTypeDefs ++= newTypeDefs

      // Skip compiler-synthetic accessors whose return type is mutable (e.g. enum
      // `$values: Array[T]`). Such accessors would otherwise trip the `checkMutableField`
      // returnType check. References to them in source code are rejected by `extractCall`.
      // Non-mutable synthetic accessors (e.g. tuple-destructure `$N$: (T1, T2)`) are
      // extracted normally below.
      case ExNonCtorFieldDef(fsym, _, _) if isSyntheticArrayAccessor(fsym) =>
        // ignore

      case ExLazyFieldDef(fsym, _, _) if isSyntheticArrayAccessor(fsym) =>
        // ignore

      // Normal fields
      case t@ExNonCtorFieldDef(fsym, _, rhs) =>
        val fd0 = extractFunction(fsym, t, Seq(), Seq(), rhs)
        val fd = fd0.copy(flags = fd0.flags ++ Seq(xt.IsField(false)) ++ extraFlags(fsym.name.toTermName))
        functions :+= fd.id
        allFunctions :+= fd

      case t@ExLazyFieldDef(fsym, _, rhs) =>
        val fd0 = extractFunction(fsym, t, Seq.empty, Seq.empty, rhs)
        val fd = fd0.copy(flags = fd0.flags ++ Seq(xt.IsField(true)) ++ extraFlags(fsym.name.toTermName))
        functions :+= fd.id
        allFunctions :+= fd

      // this case goes after `ExObjectDef` in order to explore synthetic objects that may contain
      // field initializers
      case t if (t.symbol `is` Synthetic) && !canExtractSynthetic(t.symbol) =>
        // ignore

      case ExFunctionDef(fsym, _, _, _, _) if fsym `is` Exported =>
         // ignore

      // Normal function
      case dd @ ExFunctionDef(fsym, tparams, vparams, tpt, rhs) =>
        val fd0 = extractFunction(fsym, dd, tparams, vparams, rhs)
        val fd = fd0.copy(flags = fd0.flags ++ extraFlags(fsym.name.toTermName))
        functions :+= fd.id
        allFunctions :+= fd

      case t @ ExNonCtorMutableFieldDef(fsym, _, _) if annotationsOf(fsym).contains(xt.Extern) =>
        // Ignore @extern variables in static context

      case t if t.symbol `is` Synthetic =>
        // ignore

      case t @ ExTypeDef() =>
        val td = extractTypeDef(t)
        typeDefs :+= td.id
        allTypeDefs :+= td

      case t @ ExNonCtorMutableFieldDef(_, _, _) =>
        outOfSubsetError(t, "Mutable fields in static containers such as objects are not supported")

      case Export(_, _) =>
        // ignore

      case other =>
        reporter.warning(other.sourcePos, s"Stainless does not support the following tree in static containers:\n$other")
    }

    (imports, classes, functions, typeDefs, subs, allClasses, allFunctions, allTypeDefs)
  }

  private def extractTypeDef(td: tpd.TypeDef)(using dctx: DefContext): xt.TypeDef = {
    given SourcePosition = NoSourcePosition
    val sym = td.symbol
    val id = getIdentifier(sym)
    val flags = annotationsOf(sym)
    val (tparams, body, isAbstract) = td.rhs match {
      case LambdaTypeTree(tparams, body) =>
        val typeParamsSymbols = typeParamSymbols(tparams)
        val typeParams = extractTypeParams(typeParamsSymbols)
        val tpCtx = dctx.withNewTypeParams(typeParamsSymbols zip typeParams)
        val typeBody = body match {
          // Bounded opaque type constructor: extract the alias, as below.
          case TypeBoundsTree(_, _, alias) if !alias.isEmpty => extractType(alias)(using tpCtx)
          case _ => extractType(body)(using tpCtx)
        }
        (typeParams, typeBody, false)

      // A TypeBoundsTree with a non-empty alias is a bounded opaque type
      // (e.g. `opaque type Positive <: BigInt = BigInt`): extract it as an
      // alias to its right-hand side rather than as an abstract type, like
      // we do for unbounded opaque types.
      case TypeBoundsTree(_, _, alias) if !alias.isEmpty =>
        (Seq.empty, extractType(alias), false)

      case TypeBoundsTree(lo, hi, _) =>
        val (loType, hiType) = (extractType(lo), extractType(hi))
        (Seq.empty, xt.TypeBounds(loType, hiType, Seq.empty), true)

      case tpt =>
        (Seq.empty, extractType(tpt), false)
    }

    new xt.TypeDef(
      id,
      tparams.map(xt.TypeParameterDef(_)),
      body,
      flags ++ (if (isAbstract) Seq(xt.IsAbstract) else Seq.empty)
    ).setPos(td.sourcePos)
  }

  private def extractObject(td: tpd.TypeDef): (xt.ModuleDef, Seq[xt.ClassDef], Seq[xt.FunDef], Seq[xt.TypeDef]) = {
    val template = td.rhs.asInstanceOf[tpd.Template]
    val (imports, classes, functions, typeDefs, subs, allClasses, allFunctions, allTypeDefs) = extractStatic(template.body)

    val module = xt.ModuleDef(
      getIdentifier(td.symbol),
      imports,
      classes,
      functions,
      typeDefs,
      subs
    ).setPos(td.sourcePos)

    (module, allClasses, allFunctions, allTypeDefs)
  }

  private def isValidParentType(parent: Type, inLibrary: Boolean = false): Boolean = {
    !isIgnored(parent) && !((parent frozen_=:= defn.ThrowableType) && inLibrary)
  }

  private def isValidParent(parent: tpd.Tree, inLibrary: Boolean = false): Boolean = {
    isValidParentType(parent.tpe, inLibrary)
  }

  /** Whether `sym` is a member class: a class or object defined in the body of a class or trait, or of a member object.
    *
    * Member objects are extracted as member classes without fields, which [[xlang.MemberClasses]] gives a field
    * for their outer instance: `p.O` is the instance of `O` whose outer instance is `p`.
    */
  private def isMemberClass(sym: Symbol): Boolean =
    sym.exists && sym.isClass &&
    sym.owner.isClass && !(sym.owner `is` Package) && (!(sym.owner `is` ModuleClass) || isMemberObject(sym.owner))

  /** The member object `p.O` (see `isMemberClass`). */
  private def extractMemberObject(tr: tpd.Tree, sym: Symbol)(using dctx: DefContext): xt.Expr = {
    given pos: SourcePosition = tr.sourcePos
    val ct = xt.ClassType(getIdentifier(sym.moduleClass), Seq.empty).setPos(pos)
    val outer = stripInlineMarkers(tr) match {
      case Select(qual, _) => Some(extractTree(qual))
      case t => t.tpe match {
        case TermRef(prefix, _) => extractPath(prefix)
        case _ => None
      }
    }
    outer match {
      case Some(outer) => xt.PathClassConstructor(outer, ct, Seq.empty).setPos(pos)
      case None => outOfSubsetError(tr, s"Stainless cannot determine the outer instance of ${sym.name.show} in ${tr.show}")
    }
  }

  /** Extracts the path `p` of a path-dependent type `p.C`, if it denotes a value accessible in the current context. */
  private def extractPath(prefix: Type)(using dctx: DefContext, pos: SourcePosition): Option[xt.Expr] = {
    def pathTree(tp: Type): Option[tpd.Tree] = tp match {
      case tt: ThisType => Some(tpd.This(tt.cls))
      case tr: TermRef if tr.symbol `is` Module => Some(tpd.ref(tr))
      case tr: TermRef if tr.prefix eq NoPrefix =>
        if (dctx.isVariable(tr.symbol)) Some(tpd.ref(tr)) else None
      case tr: TermRef => tr.prefix match {
        case pre: ThisType if pre.cls.isStaticOwner => Some(tpd.ref(tr))
        case pre => pathTree(pre).map(tpd.select(_)(tr))
      }
      case _ => None
    }
    pathTree(prefix).flatMap { tree =>
      try Some(extractTree(tree.withSpan(pos.span)))
      catch { case _: frontend.UnsupportedCodeException => None }
    }
  }

  /** The prefix `p` of the type `p.C[T1, ..., Tn]`. */
  private def typePrefix(tpe: Type): Type = tpe.widenDealias match {
    case tr: TypeRef => tr.prefix
    case AppliedType(tr: TypeRef, _) => tr.prefix
    case RefinedType(parent, _, _) => typePrefix(parent)
    case AnnotatedType(tp, _) => typePrefix(tp)
    case _ => NoPrefix
  }

  /** The class given as self type of the class `cls`, if it is a strict subclass of `cls`.
    *
    * Within `cls`, `this` is an instance of its self type: the Scala compiler ensures that every
    * concrete subclass of `cls` conforms to it (see `stainless.extraction.xlang.SelfTypes`).
    */
  private def selfTypeClass(cls: Symbol)(using pos: SourcePosition): Option[Symbol] =
    if (!cls.isClass || (cls `is` ModuleClass)) None
    else cls.asClass.givenSelfType match {
      case NoType => None
      case st =>
        st.widenDealias.classSymbols.filterNot(c => cls.derivesFrom(c)) match {
          case Seq() => None
          case Seq(self) if self.derivesFrom(cls) && self.typeParams.isEmpty && cls.typeParams.isEmpty => Some(self)
          case _ => outOfSubsetError(pos, s"Stainless only supports self types that are a subclass of the class (${st.show} in ${cls.name.show})")
        }
    }

  /** `this` within the class `cls` of type `ct`, which has the type of the self type of `cls` if any. */
  private def extractThis(cls: Symbol, ct: xt.ClassType)(using pos: SourcePosition): xt.Expr =
    selfTypeClass(cls) match {
      case Some(self) => xt.This(xt.ClassType(getIdentifier(self), Seq.empty).setPos(pos)).setPos(pos)
      case None => xt.This(ct).setPos(pos)
    }

  /** The type `p.C`, where `C` is a member class (see `stainless.extraction.xlang.MemberClasses`). */
  private def memberClassType(ct: xt.ClassType, cls: Symbol, prefix: Type)(using dctx: DefContext, pos: SourcePosition): xt.Type =
    if (!isMemberClass(cls)) ct
    else extractPath(prefix) match {
      case Some(path) => xt.PathType(path, ct).setPos(pos)
      // The outer instance gives the type arguments of the enclosing classes (see `stainless.extraction.xlang.MemberClasses`)
      case None if cls.ownersIterator.drop(1).takeWhile(_.isClass).exists(_.typeParams.nonEmpty) =>
        outOfSubsetError(pos, s"Stainless does not support the type ${prefix.show}#${cls.name.show} of a member class of a generic class without a stable path")
      case None => ct
    }

  /** Does the class `sym` itself override `equals(Any)`? The `equals` that the compiler generates for case classes
    * is synthetic, and compares the fields as Stainless does. */
  private def overridesEquals(sym: ClassSymbol): Boolean =
    sym.info.decls.exists(isUserEquals)

  /** Is `sym` an `equals(Any)` method written by the user? */
  private def isUserEquals(sym: Symbol): Boolean =
    sym.name == nme.equals_ && (sym `is` Method) && !(sym `is` Synthetic) && sym.owner.isClass &&
      (sym.info.paramInfoss match {
        case List(List(tpe)) => tpe =:= defn.AnyType
        case _ => false
      })

  /** The flag of a class that extends `stainless.lang.Quotient`, which names its method `eqv`. The trait
    * is ignored, so it isn't a parent of the class for Stainless (see `stainless.extraction.innerfuns.QuotientEncoding`). */
  private def isQuotientParent(parent: tpd.Tree): Boolean =
    parent.tpe.typeSymbol.fullName.toString == "stainless.lang.Quotient"

  private def quotientFlag(sym: ClassSymbol, template: tpd.Template)(using pos: SourcePosition): Option[xt.Flag] =
    if (!template.parents.exists(isQuotientParent)) None
    else sym.info.decl(termName("eqv")).symbol match {
      case eqv if eqv.exists && (eqv `is` Method) => Some(xt.QuotientClass(getIdentifier(eqv)))
      case _ => outOfSubsetError(pos, s"The quotient ${sym.name.show} must define its method `eqv` itself")
    }

  private def extractClass(td: tpd.TypeDef)(using dctx: DefContext): (xt.ClassDef, Seq[xt.FunDef], Seq[xt.TypeDef], Seq[xt.ClassDef]) = {
    val sym = td.symbol.asClass
    val id = getIdentifier(sym)
    val template = td.rhs.asInstanceOf[tpd.Template]

    val isValueClass = template.parents.exists(_.tpe.typeSymbol == defn.AnyValClass)
    val isAbstractClass = sym `isOneOf` AbstractOrTrait
    val annots = annotationsOf(sym)
    val flags = annots ++
      (if (isValueClass) Some(xt.ValueClass) else None) ++
      (if (isAbstractClass) Some(xt.IsAbstract) else None) ++
      (if (isExtensible(sym)) Some(xt.IsExtensible) else None) ++
      (if (sym `is` Sealed) Some(xt.IsSealed) else None) ++
      (if ((sym `is` ModuleClass) && (sym `is` Case)) Some(xt.IsCaseObject) else None) ++
      (if (sym `is` ModuleClass) Some(xt.IsObject) else None) ++
      (if (isMemberClass(sym)) Some(xt.IsMemberOf(getIdentifier(sym.owner))) else None) ++
      (if (sym `is` Trait) Some(xt.IsTrait) else None) ++
      selfTypeClass(sym)(using td.sourcePos).map(self => xt.SelfType(xt.ClassType(getIdentifier(self), Seq.empty).setPos(td.sourcePos))) ++
      (if (!isAbstractClass && !isValueClass && !(sym `is` Case) && !(sym `is` ModuleClass)) Some(xt.IsPlainClass) else None) ++
      (if (overridesEquals(sym)) Some(xt.OverridesEquals) else None) ++
      quotientFlag(sym, template)(using td.sourcePos)

    val tparams = extractTypeParams(sym.asClass.typeParams)(using DefContext())

    val isMember = isMemberClass(sym)
    if (!sym.owner.isClass && isMemberClass(sym.owner.enclosingClass))
      outOfSubsetError(td.sourcePos, "Stainless does not support local classes within classes nested in classes or traits")
    if (isMember && sym.owner.isValueClass)
      outOfSubsetError(td.sourcePos, "Stainless does not support classes nested in value classes")

    val tpCtx = dctx.copy(tparams = dctx.tparams ++ (sym.asClass.typeParams zip tparams))

    val inLibrary = flags exists (_.name == "library")
    val parents = template.parents
      .filter(isValidParent(_, inLibrary))
      .filterNot(isQuotientParent)
      .map(p => extractType(p.tpe)(using tpCtx.setResolveTypes(true), p.sourcePos).stripToplevelRefinement)
      .collect {
        case ct: xt.ClassType => ct
        case lct: xt.LocalClassType => lct.toClassType
      }
    if (template.parents.exists(isQuotientParent) && parents.nonEmpty)
      outOfSubsetError(td.sourcePos, s"The quotient ${sym.name.show} cannot extend other classes or traits")

    val vds = template.body.collect {
      case vd: tpd.ValDef if !vd.symbol.is(Accessor) && (vd.symbol.is(ParamAccessor) || vd.symbol.is(CaseAccessor)) => vd
    }

    val filteredVds = vds.filter(vd => !isIgnoredParameterType(vd.tpe))

    // The fields of an @extern class are @extern: their types may be unknown to Stainless, and
    // they are mutable unless the class or the field is @pure. The class is then opaque.
    val isExternClass = flags contains xt.Extern
    val inheritedFieldFlags = if (isExternClass) Seq(xt.Extern) ++ flags.filter(_ == xt.IsPure) else Seq()

    val fields = filteredVds map { case vd =>
      val vdSym = vd.symbol
      val id = getIdentifier(vdSym)
      val ownFlags0 = annotationsOf(vdSym, ignoreOwner = true)
      // Scala keeps the `@ignore` of a constructor parameter on the parameter only, as `ignore` has no meta-annotation,
      // while `@gencVisible` is also on the field: an `@ignore @gencVisible` field is removed for verification only
      val ownFlags =
        if (ownFlags0.contains(xt.GencVisible) && !ownFlags0.contains(xt.Ignore) &&
            sym.primaryConstructor.paramSymss.flatten.exists(p => p.name == vdSym.name && annotationsOf(p, ignoreOwner = true).contains(xt.Ignore)))
          ownFlags0 :+ xt.Ignore
        else ownFlags0
      val flags = ownFlags ++ inheritedFieldFlags.filterNot(ownFlags.contains)
      if (flags.contains(xt.IsInternallyMutable) && !(vdSym `is` Private))
        outOfSubsetError(vd, "Fields annotated with @internallyMutable must be private")
      val tpe = stainlessType(vd.tpt.tpe)(using tpCtx, vd.tpt.sourcePos)
      val (isExtern, isPure) = (flags contains xt.Extern, flags contains xt.IsPure)
      val isMutable = (vdSym `is` Mutable) || isExtern && !isPure

      (if (isMutable) xt.VarDef(id, tpe, flags) else xt.ValDef(id, tpe, flags)).setPos(vd.sourcePos)
    }

    val fieldsMap = filteredVds.zip(fields).map {
      case (vd, field) => (vd.symbol, field.tpe)
    }.toOrderedMap

    val hasExternFields = fields.exists(_.flags.contains(xt.Extern))
    val hasGencVisibleFields = fields.exists(f => f.flags.contains(xt.Ignore) && f.flags.contains(xt.GencVisible))

    val classType = extractType(td.tpe)(using tpCtx, td.sourcePos).stripToplevelRefinement match {
      case ct: (xt.ClassType | xt.LocalClassType) => ct
      case t => outOfSubsetError(td.sourcePos, s"Unexpected type for class $id: $t")
    }

    var invariants: Seq[xt.Expr] = Seq.empty
    var methods: Seq[xt.FunDef] = Seq.empty
    var typeMembers: Seq[xt.TypeDef] = Seq.empty
    // Member classes, along with their methods and type members
    var memberClasses: Seq[xt.ClassDef] = Seq.empty
    var memberFunctions: Seq[xt.FunDef] = Seq.empty
    var memberTypeDefs: Seq[xt.TypeDef] = Seq.empty

    // We collect the methods and fields
    for ((d, i) <- template.body.zipWithIndex) d match {
      case tpd.EmptyTree =>
        // ignore

      case cd @ ExClassDef() if isMemberClass(cd.symbol) && !annotationsOf(cd.symbol).contains(xt.Ignore) =>
        val (mcd, mfuns, mtds, mcds) = extractClass(cd)(using tpCtx)
        memberClasses ++= mcd +: mcds
        memberFunctions ++= mfuns
        memberTypeDefs ++= mtds

      // The companion objects of member case classes: their `apply` and `unapply` are extracted as
      // constructors and patterns of the member case classes. Those that hold the default arguments of
      // the constructor are extracted as member objects, as calls refer to these defaults through them.
      case t if (t.symbol `is` Module) && (t.symbol `is` Synthetic) && !(t.symbol `is` Case) &&
                (t.symbol.companionClass.exists && isMemberClass(t.symbol.companionClass)) &&
                !(t match {
                  // `<init>$default$N`, the default arguments of the constructor
                  case td: tpd.TypeDef => td.rhs.asInstanceOf[tpd.Template].body.exists(d => d.symbol.name.toString.startsWith("$lessinit$greater$default$"))
                  case _ => false
                }) =>
        // ignore

      // Member objects (case objects are matched as classes above)
      case od: tpd.TypeDef if (od.symbol `is` ModuleClass) && isMemberClass(od.symbol) && !annotationsOf(od.symbol).contains(xt.Ignore) =>
        val (mcd, mfuns, mtds, mcds) = extractClass(od)(using tpCtx)
        memberClasses ++= mcd +: mcds
        memberFunctions ++= mfuns
        memberTypeDefs ++= mtds

      // The values holding member objects, which are referred to as constructions of their class
      case vd: tpd.ValDef if vd.symbol `is` Module =>
        // ignore

      case _: tpd.Import =>
        // ignore

      case vd: tpd.ValDef =>
        if isIgnoredParameterType(vd.tpe) then
          // ignore
          ()
        else
          methods ++= extractAccessor(classType, isAbstractClass, vd, i)(using tpCtx)

      case t if t.symbol.is(Synthetic) && !canExtractSynthetic(t.symbol) =>
        // ignore

      case t if isIgnoredDefinition(t.symbol) && !(t.symbol `is` CaseAccessor) =>
        // ignore

      case DefDef(nme.CONSTRUCTOR, _, _, _) =>
        // ignore

      case td @ TypeDef(_, _) if td.symbol `is` Param =>
        // ignore

      // Class invariants
      case ExRequiredExpression(body, isStatic) =>
        def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x
        invariants :+= wrap(extractTree(body)(using tpCtx))

      // We cannot extract copy method if the class has extern fields as
      // the type of copy and the getters mention what might be a type we
      // cannot extract. Nor if it has @ignore @gencVisible fields, which
      // verification removes, as the getters access them.
      case ExFunctionDef(fsym, _, _, _, _)
        if (hasExternFields || hasGencVisibleFields) && (isCopyMethod(fsym) || isDefaultGetter(fsym)) =>
          () // ignore

      // We also need to ignore copy methods for ignored parameter types
      // as they might mention types we do not want to extract, e.g., ClassTag
      case ExFunctionDef(fsym, tyParams, params, retTy, _)
        if (params.exists(vd => isIgnoredParameterType(vd.tpe)) || isIgnoredParameterType(retTy)) && (isCopyMethod(fsym) || isDefaultGetter(fsym)) =>
          () // ignore

      case ExFunctionDef(fsym, _, _, _, _) if fsym `is` Exported =>
        // ignore

      // The compiler's super accessors of traits, whose calls are extracted as super calls
      case ExFunctionDef(fsym, _, _, _, _) if fsym.name.is(NameKinds.SuperAccessorName) =>
        // ignore

      // Normal methods
      case dd @ ExFunctionDef(fsym, tparams, vparams, _, rhs) =>
        methods :+= extractFunction(fsym, dd, tparams, vparams, rhs)(using tpCtx)

      case t @ ExFieldSetterFunction(setterSym, fieldSym, _, vparam, rhs) =>
        val setterFn0 = extractFunction(setterSym, t, Seq.empty, List(vparam), rhs)(using tpCtx)
        val accessorOf =
          if (rhs == tpd.EmptyTree) None
          else Some(getIdentifier(fieldSym))
        val setterFn = setterFn0.copy(flags = setterFn0.flags ++ Seq(xt.IsAccessor(accessorOf)))
        methods :+= setterFn

      case td @ TypeDef(_, _) if !td.isClassDef =>
        typeMembers :+= extractTypeDef(td)(using tpCtx)

      case d if d.symbol `is` Synthetic =>
        // ignore

      case Export(_, _) =>
        // ignore

      // Not a warning: the tree would be dropped, together with the assertions it may contain
      case other =>
        outOfSubsetError(other, s"In class $id, Stainless does not support:\n$other")
    }

    methods ++= extractParentArguments(sym, template, classType, inLibrary)(using tpCtx)

    val optInv = if (invariants.isEmpty) None else Some({
      val id = symbolMapping.fetchInvIdForClass(sym)
      val pos = inox.utils.Position.between(invariants.map(_.getPos).min, invariants.map(_.getPos).max)
      new xt.FunDef(id, Seq.empty, Seq.empty, xt.BooleanType().setPos(pos),
        if (invariants.size == 1) invariants.head else xt.And(invariants).setPos(pos),
        (Seq(xt.IsInvariant) ++
          annots.filterNot(annot =>
            annot == xt.IsMutable ||
              annot.name == "cCode.export" ||
              annot.name.startsWith("cCode.global")
          )
        ).distinct
      ).setPos(pos)
    })

    val allMethods = (methods ++ optInv).map(fd => fd.copy(flags = fd.flags :+ xt.IsMethodOf(id)))
    val allTypeMembers = typeMembers.map(td => td.copy(flags = td.flags :+ xt.IsTypeMemberOf(id)))

    val xcd = new xt.ClassDef(
      id,
      tparams.map(xt.TypeParameterDef(_)),
      parents,
      fields,
      flags
    ).setPos(sym.sourcePos)

    (xcd, allMethods ++ memberFunctions, allTypeMembers ++ memberTypeDefs, memberClasses)
  }

  // The overrides of the accessors of concrete parents' fields, see `extractParentArguments`
  private val parentArgumentIds = MutableOrderedMap[(Symbol, Symbol), SymbolIdentifier]()

  /** The arguments that the class `sym` passes to the constructor of a concrete parent class `C`, as
    * overrides of the accessors of the fields of `C`: `class D(y: BigInt) extends C(y * 2)` gets the
    * method `def x: BigInt = this.y * 2` for the field `x` of `C`.
    *
    * As the arguments may only refer to the constructor parameters of `sym`, which are its fields, they
    * are evaluated in each access instead of once at construction. [[xlang.ConcreteParents]] then makes
    * the accessors of the fields of `C` abstract.
    */
  private def extractParentArguments(sym: ClassSymbol, template: tpd.Template, classType: xt.ClassType | xt.LocalClassType, inLibrary: Boolean)
                                    (using dctx: DefContext): Seq[xt.FunDef] = {
    def constructorArgs(t: tpd.Tree): Option[List[tpd.Tree]] = t match {
      case Apply(fn, args) => constructorArgs(fn).map(_ ++ args)
      case TypeApply(fn, _) => constructorArgs(fn)
      case Select(New(_), nme.CONSTRUCTOR) => Some(Nil)
      case _ => None
    }

    val thiss = classType match {
      case ct: xt.ClassType => xt.This(ct)
      case lct: xt.LocalClassType => xt.LocalThis(lct)
    }

    // The constructor parameters of `sym` stand for its fields
    val ownFields = sym.paramAccessors.filter(acc => acc.isTerm && !acc.is(Method))
    val paramVars: Map[Symbol, () => xt.Expr] = template.constr.termParamss.flatten.flatMap { vd =>
      ownFields.find(_.name == vd.name).filterNot(acc => isIgnoredParameterType(acc.info)).toSeq.flatMap { acc =>
        val sel = () => classSelector(classType, thiss, getIdentifier(acc))
        Seq(vd.symbol -> sel, acc -> sel)
      }
    }.toOrderedMap
    val argCtx = dctx.copy(vars = dctx.vars ++ paramVars)

    template.parents.filter(isValidParent(_, inLibrary)).flatMap { parent =>
      // The Stainless version of a Java exception gets the message of the arguments to its Java constructor
      val javaException = javaExceptions.get(parent.tpe.typeSymbol)
      val psym = javaException.getOrElse(parent.tpe.typeSymbol)
      val parentTpe = javaException.map(_.typeRef).getOrElse(parent.tpe)
      val fields = if (psym.isClass && !(psym `isOneOf` AbstractOrTrait)) psym.asClass.paramAccessors.filter(acc => acc.isTerm && !acc.is(Method)) else Nil
      if (fields.isEmpty) Seq.empty
      else {
        val args = constructorArgs(parent).getOrElse(
          outOfSubsetError(parent.sourcePos, s"Stainless does not support this call to the constructor of ${psym.name}"))
        if (javaException.isEmpty && args.size != fields.size)
          outOfSubsetError(parent.sourcePos, s"Stainless does not support this call to the constructor of ${psym.name}")

        val values: Seq[(Symbol, SourcePosition, () => xt.Expr)] =
          if (javaException.isDefined)
            Seq((fields.head, parent.sourcePos, () => extractExceptionMessage(args, parent.sourcePos)(using argCtx)))
          else
            (fields zip args).map((acc, arg) => (acc, arg.sourcePos, () => extractTree(arg)(using argCtx)))

        values.filterNot((acc, _, _) => isIgnoredParameterType(acc.info)).map { (acc, pos, value) =>
          val accessorId = getFieldAccessorIdentifier(acc)
          val id = parentArgumentIds.getOrElseUpdate((sym, acc), SymbolIdentifier(accessorId.symbol))
          val retType = stainlessType(parentTpe.memberInfo(acc).widenExpr)(using dctx, pos)
          new xt.FunDef(
            id,
            Seq.empty,
            Seq.empty,
            retType,
            value(),
            Seq(xt.Synthetic)
          ).setPos(pos)
        }
      }
    }
  }

  /** The message of an exception built with the arguments `args` of the constructor of a Java exception.
    *
    * It is the first argument if it is a string, and the empty string otherwise, or if Stainless cannot
    * extract it, as for string interpolations of values that aren't strings.
    */
  private def extractExceptionMessage(args: Seq[tpd.Tree], pos: SourcePosition)(using dctx: DefContext): xt.Expr = {
    def empty = xt.StringLiteral("").setPos(pos)
    args.headOption.filter(_.tpe <:< defn.StringType) match {
      case Some(msg) =>
        try extractTree(msg)
        catch {
          case e: frontend.UnsupportedCodeException =>
            reporter.warning(msg.sourcePos, s"Stainless cannot extract this exception message, and uses the empty string instead")
            empty
        }
      case None => empty
    }
  }

  private def extractAccessor(classType: xt.ClassType | xt.LocalClassType, isAbstractClass: Boolean, vd: tpd.ValDef, fieldPos: Int)(using dctx: DefContext): Seq[xt.FunDef] = {
    val vdSym = vd.symbol
    val retType = extractType(vd.tpt)
    val thiss = classType match {
      case ct: xt.ClassType => xt.This(ct)
      case lct: xt.LocalClassType => xt.LocalThis(lct)
    }
    vd match {
      case ExCtorFieldDef(_, _, _) | ExCtorMutableFieldDef(_, _, _) =>
        // Constructor fields are mapped to an xt.Field
        // We however need to create an accessor function for them.
        val fieldId = getIdentifier(vdSym)
        val accessorFnId = getFieldAccessorIdentifier(vdSym)
        val accessorFnDef = new xt.FunDef(
          accessorFnId,
          Seq.empty,
          Seq.empty,
          retType,
          classSelector(classType, thiss, fieldId),
          commonFunctionFlags(vdSym, isAbstract = false) ++ Seq(xt.IsAccessor(Some(fieldId)))
        ).setPos(vdSym.sourcePos)
        Seq(accessorFnDef)

      // GenC compiles the @ignore @gencVisible definitions, but not the mutable fields of the bodies of classes
      case ExNonCtorMutableFieldDef(_, _, _) if annotationsOf(vdSym).contains(xt.GencVisible) =>
        outOfSubsetError(vd, s"GenC cannot compile the @gencVisible variable ${vd.name.show}, as it is declared in the body of " +
          s"${vdSym.owner.name.show}. Make ${vd.name.show} a constructor parameter: `@ignore @gencVisible var ${vd.name.show}` is then a field for GenC, which verification does not see.")

      case ExNonCtorMutableFieldDef(_, _, _) if annotationsOf(vdSym).contains(xt.Ignore) =>
        Seq.empty // ignore such field. This helps build wrappers

      case ExNonCtorMutableFieldDef(_, _, _) if !(vdSym.owner `isOneOf` AbstractOrTrait) =>
        outOfSubsetError(vd, s"Mutable fields in concrete classes cannot appear in the body of the class. Consider making ${vd.name.show} a constructor parameter.")

      case ExNonCtorMutableFieldDef(_, _, rhs) if rhs != tpd.EmptyTree =>
        outOfSubsetError(vd, "Mutable fields in traits or abstract classes cannot have default values")

      // GenC compiles the @ignore @gencVisible fields, which verification removes
      case ExNonCtorFieldDef(_, _, _) if vd.rhs != tpd.EmptyTree && isIgnoredDefinition(vdSym) =>
        Seq.empty // ignore such field. This helps build wrappers

      case ExNonCtorFieldDef(_, _, _) if vd.rhs != tpd.EmptyTree =>
        {
          // Non-constructor fields are not mapped to an xt.Field
          // Instead, they are mapped to a @field-annotated function, which holds their initialiser.
          // This is the case for abstract classes and traits too: a subclass may override the accessor,
          // but the initialiser still runs when an instance is created, so it is verified on its own.
          val fieldId = getIdentifier(vdSym)
          val flags = commonFunctionFlags(vdSym, isAbstract = false)
          val fieldFnDef = new xt.FunDef(
            fieldId,
            Seq.empty,
            Seq.empty,
            retType,
            extractTree(vd.rhs),
            // The initialiser is final: a subclass may only override the accessor
            (flags ++ Seq(xt.IsField(vd.symbol `is` Lazy), xt.FieldDefPosition(fieldPos), xt.Final)).distinct
          ).setPos(vdSym.sourcePos)
          // Like for constructor fields, however, we still need to create an @accessor-annotated function.
          val accessorFnId = getFieldAccessorIdentifier(vdSym)
          val accessorFnDef = new xt.FunDef(
            accessorFnId,
            Seq.empty,
            Seq.empty,
            retType,
            methodInvocation(classType, thiss, fieldId, Seq.empty, Seq.empty),
            flags ++ Seq(xt.IsAccessor(Some(fieldId)))
          ).setPos(vdSym.sourcePos)
          Seq(fieldFnDef, accessorFnDef)
        }

      case ExLazyFieldDef(_, _, _) if vd.rhs != tpd.EmptyTree =>
        // Lazy fields follow a special treatment. We blindly follow what is done by the Scalac frontend.
        // This definition acts both as a field and as an accessor (though we must not annotate it with @accessor)
        val id = getFieldAccessorIdentifier(vdSym) // Not getIdentifier on purpose
        val flags = commonFunctionFlags(vdSym, isAbstract = false)
        val fieldFnDef = new xt.FunDef(
          id,
          Seq.empty,
          Seq.empty,
          retType,
          extractTree(vd.rhs),
          flags ++ Seq(xt.IsField(true)) // No xt.FieldDefPosition on purpose
        ).setPos(vdSym.sourcePos)
        Seq(fieldFnDef)

      case ExNonCtorFieldDef(_, _, _) | ExNonCtorMutableFieldDef(_, _, _) =>
        assert(vd.rhs == tpd.EmptyTree)
        // Abstract vals (that may occur in abstract classes and traits) are neither mapped to an xt.Field nor to a @field-annotated function
        // Instead, they only get an abstract @accessor-annotated function.
        val accessorFnId = getFieldAccessorIdentifier(vdSym)
        val accessorFnDef = new xt.FunDef(
          accessorFnId,
          Seq.empty,
          Seq.empty,
          retType,
          xt.NoTree(retType),
          // For some reasons, the Scalac frontend annotates these abstract vals as @fieldDefPosition, even though they are not @field.
          // We do the same here: latter Stainless phases may depend on this oddity.
          commonFunctionFlags(vdSym, isAbstract = true) ++ Seq(xt.FieldDefPosition(fieldPos), xt.IsAccessor(None))
        ).setPos(vdSym.sourcePos)
        Seq(accessorFnDef)

      case _ if vdSym.is(Synthetic) || annotationsOf(vdSym).contains(xt.Ignore) => 
        // ignore
        Seq.empty

      case vd =>
        reporter.warning(vd.sourcePos, s"Stainless does not support:\n$vd")
        Seq.empty
    }
  }

  // Concrete classes that Scala lets be extended (see `xlang.ConcreteParents`)
  private def isExtensible(cls: Symbol): Boolean =
    cls.isClass && !(cls `isOneOf` AbstractOrTrait) && !(cls `is` Final) && !(cls `is` ModuleClass)

  private def commonFunctionFlags(sym: Symbol, isAbstract: Boolean): Seq[xt.Flag] = {
    // Subclasses override the accessors of the fields of extensible classes with the arguments they pass to
    // their constructors, so these accessors aren't final (`xlang.ConcreteParents` adds the flag back)
    val isFinal = sym.isEffectivelyFinal && !((sym `is` ParamAccessor) && isExtensible(sym.owner))
    var flags = annotationsOf(sym).filterNot(annot => annot == xt.IsMutable || annot.name == "inlineInvariant") ++
      (if ((sym `is` Implicit) && (sym `is` Synthetic)) Seq(xt.Inline, xt.Synthetic) else Seq()) ++
      (if (sym `is` Inline) Seq(xt.Inline) else Seq()) ++
      (if (sym `is` Private) Seq(xt.Private) else Seq()) ++
      (if (isFinal) Seq(xt.Final) else Seq()) ++
      (if (isDefaultGetter(sym) || isCopyMethod(sym)) Seq(xt.Synthetic, xt.Inline) else Seq())

    if (sym.name == nme.unapply) {
      val isEmptyDenot = typer.Applications.extractorMember(sym.info.finalResultType, nme.isEmpty)
      val getDenot = typer.Applications.extractorMember(sym.info.finalResultType, nme.get)
      flags :+= xt.IsUnapply(getIdentifier(isEmptyDenot.symbol), getIdentifier(getDenot.symbol))
    }

    if (isAbstract)
      flags :+= xt.IsAbstract

    // `==` calls `equals` (see `stainless.extraction.methods.UserEquality`), and it must not have side effects:
    // the flag makes the effect checks reject an `equals` that has some
    if (isUserEquals(sym))
      flags :+= xt.IsPure

    flags.distinct
  }

  private def extractFunction(
    sym: Symbol,
    tree: tpd.ValOrDefDef,
    tparams: Seq[tpd.TypeDef],
    vparams: Seq[tpd.ValDef],
    rhs: tpd.Tree,
    typeParams: Option[Seq[xt.TypeParameter]] = None
  )(using dctx: DefContext): xt.FunDef = {
    def isByName(param: tpd.ValDef) = param.tpt match {
      case ByNameTypeTree(_) => true
      case tt@TypeTree() => tt.tpe match {
        case _: ExprType => true
        case _ => false
      }
      case _ => false
    }

    // Type params of the function itself
    val extparams = typeParamSymbols(tparams)
    val ntparams = typeParams.getOrElse(extractTypeParams(extparams))

    val tctx = dctx.copy(tparams = dctx.tparams ++ (extparams zip ntparams).toOrderedMap)

    val filteredVParams = vparams.filter(param => !isIgnoredParameterType(param.tpe))
    // vparams should never be used again, only filteredVParams

    val (newParams, nctx) = filteredVParams.foldLeft((Seq.empty[xt.ValDef], tctx)) {
      case ((vds, vctx), param) =>
        val paramSym: Symbol = param.symbol
        val byName = isByName(param)
        val ptpe = stainlessType(param.tpt.tpe)(using vctx, paramSym.sourcePos)
        val tpe = if (byName) xt.FunctionType(Seq(), ptpe).setPos(paramSym.sourcePos) else ptpe
        val flags = annotationsOf(paramSym, ignoreOwner = true)
        val vd = xt.ValDef(getIdentifier(paramSym), tpe, flags).setPos(paramSym.sourcePos)
        val expr = if (byName) {
          () => xt.Application(vd.toVariable, Seq()).setPos(vd)
        } else {
          () => vd.toVariable
        }
        (vds :+ vd, vctx.withNewVar(param.symbol -> expr))
    }

    val id = getIdentifier(sym)
    val isAbstract = rhs == tpd.EmptyTree
    val flags = commonFunctionFlags(sym, isAbstract)
    // GenC compiles the @gencVisible functions, whose bodies are thus extracted as any other body: they have to be
    // supported. Unless they are implemented in C with @cCode.function or dropped with @cCode.drop: their bodies are
    // then ignored, as those of the other @extern functions, and can use any feature of Scala.
    val isManual = flags.exists(flag => flag.name == "cCode.function" || flag.name == "cCode.drop")
    val isCompiledByGenC = (flags contains xt.GencVisible) && !isManual

    assert(filteredVParams.length == newParams.length)
    val paramsMap = (filteredVParams zip newParams).map { case (param, vd) =>
      param.symbol -> (if (isByName(param)) () => xt.Application(vd.toVariable, Seq()).setPos(vd.toVariable) else () => vd.toVariable)
    }.toOrderedMap

    val fctx = nctx
      .withNewVars(paramsMap)
      .copy(tparams = dctx.tparams ++ (tparams.map(_.symbol) zip ntparams))
      .copy(isExtern = dctx.isExtern || ((flags contains xt.Extern) && !isCompiledByGenC))

    lazy val retType = extractType(tree.tpt)(using nctx)
    val (finalBody, returnType) = if (isAbstract) {
      (xt.NoTree(retType).setPos(sym.sourcePos), retType)
    } else {
      val fullBody = xt.exprOps.flattenBlocks(extractTreeOrNoTree(rhs)(using fctx))
      val localClasses = xt.exprOps.collect[xt.LocalClassDef] {
        case xt.LetClass(lcds, _) => lcds.toOrderedSet
        case _ => OrderedSet()
      } (fullBody)
      if (localClasses.isEmpty) (fullBody, retType)
      else {
        // If the function contains local classes, we need to add those to the
        // context in order to type its body.
        val tctx = localClasses.toSeq.foldLeft(nctx)(_ `withLocalClass` _)

        val returnType = stainlessType(sym.info.finalResultType)(using tctx, sym.sourcePos)
        val bctx = fctx.copy(localClasses = fctx.localClasses ++ tctx.localClasses)
        // FIXME: `flattenBlocks` should not change the positions that appear in `ntparams`
        (xt.exprOps.flattenBlocks(extractTreeOrNoTree(rhs)(using bctx)), returnType)
      }
    }

    // For @extern function, check that their extracted body does not contain further specs that couldn't be extracted out.
    // For instance, this is fine:
    //   @extern
    //   def f(x: BigInt): Unit = {
    //      require(x >= 10)
    //      val t = x + 3
    //   }
    // the `require(x >= 10)` will be recognized and treated as a precondition, and the extracted body (val t = x + 3),
    // does not contain any further specs.
    // On the other hand, the following will be rejected:
    //    @extern
    //    def f(x: BigInt): Unit = {
    //      var t = x
    //      t += 1
    //      require(t >= 10)
    //    }
    // The `require(t >= 10)` won't be recognized as a precondition (due to the presence of impure constructs)
    // even though that is the intent. As such, it would be wise to reject the program.
    object KeywordChecker extends xt.ConcreteStainlessSelfTreeTraverser {
      override def traverse(e: xt.Expr) = {
        e match {
          case _: xt.Require =>
            outOfSubsetError(e.getPos, s"This require does not appear at the top-level of this @extern function.")
          case _: xt.Ensuring =>
            outOfSubsetError(e.getPos, s"This ensuring does not appear not at the top-level of this @extern function.")
          case _: xt.Reads =>
            outOfSubsetError(e.getPos, s"This reads does not appear at the top-level of this @extern function.")
          case _: xt.Modifies =>
            outOfSubsetError(e.getPos, s"This modifies does not appear at the top-level of this @extern function.")
          case _ =>
            ()
        }
        super.traverse(e)
      }
    }

    val fullBody = if (fctx.isExtern) {
      val specced = xt.exprOps.BodyWithSpecs(finalBody)
      specced.bodyOpt foreach { KeywordChecker.traverse }
      specced.withBody(xt.NoTree(returnType)).reconstructed.setPos(rhs.sourcePos)
    } else {
      finalBody
    }

    val obsEquivFlag = observationallyEquivalentFlag(newParams, fullBody).toSeq

    val witnessFlags = if (isAbstract) Seq.empty else extractRequireWitnesses(rhs)(using fctx)
    // Local functions are lifted later on, with additional parameters for the variables they capture
    if (witnessFlags.nonEmpty && sym.owner.isTerm)
      outOfSubsetError(sym.sourcePos, "requireWitness is not supported in local functions")

    new xt.FunDef(
      id,
      ntparams.map(tp => xt.TypeParameterDef(tp)),
      newParams,
      returnType,
      fullBody,
      (flags ++ obsEquivFlag ++ witnessFlags).distinct
    ).setPos(sym.sourcePos)
  }

  /** Extracts the `requireWitness(call)` statements of the body of a function as `RequireWitness`
    * flags of the function. They are not part of its body, which drops them: the calls they give
    * as witnesses are never evaluated, and are not recursive calls of the function.
    * Nested local functions and local classes are skipped: they are handled by their own `extractFunction` call.
    */
  private def extractRequireWitnesses(rhs: tpd.Tree)(using dctx: DefContext): Seq[xt.Flag] = {
    val witnesses = new tpd.TreeAccumulator[List[tpd.Tree]] {
      override def apply(acc: List[tpd.Tree], tree: tpd.Tree)(using DottyContext): List[tpd.Tree] = tree match {
        case ExRequireWitnessExpression(call) => call :: acc
        case _: tpd.DefDef | _: tpd.TypeDef => acc
        case _ => foldOver(acc, tree)
      }
    }.apply(Nil, rhs).reverse
    witnesses.map(call => xt.RequireWitness(extractTree(call)))
  }

  /** Returns the `IsObservationallyEquivalent` flag of the function with the given parameters and (extracted)
    * full body, if one of the top-level conjuncts of its postcondition is `sameAs(f(args))` applied to the result.
    * `f` must be a top-level function (not a method or a local function), so that its only effects are on its
    * arguments. The flag records the parameters of the function that appear in `args` (see `SameAsLowering`).
    *
    * Any other occurrence of `sameAs` in the body or specs of the function (e.g. under a disjunction or a
    * negation, or in a precondition) is rejected, since it would not guarantee observational equivalence.
    * Nested local functions and local classes are skipped: they are checked by their own `extractFunction` call.
    */
  private def observationallyEquivalentFlag(params: Seq[xt.ValDef], fullBody: xt.Expr): Option[xt.Flag] = {
    def stripGhost(e: xt.Expr): xt.Expr = e match {
      case xt.Annotated(inner, flags) if flags.contains(xt.Ghost) => stripGhost(inner)
      case _ => e
    }

    def conjuncts(e: xt.Expr): Seq[xt.Expr] = stripGhost(e) match {
      case xt.And(es) => es.flatMap(conjuncts)
      case other => Seq(other)
    }

    val allowed: Seq[xt.SameAs] = xt.exprOps.BodyWithSpecs(fullBody).specs.flatMap {
      case xt.exprOps.Postcondition(xt.Lambda(Seq(res), post)) =>
        conjuncts(post).collect {
          case xt.Application(sa: xt.SameAs, Seq(v: xt.Variable)) if v.id == res.id => sa
        }
      case _ => Seq.empty
    }

    object SameAsChecker extends xt.ConcreteStainlessSelfTreeTraverser {
      override def traverse(e: xt.Expr): Unit = e match {
        case xt.LetRec(_, body) => traverse(body)
        case xt.LetClass(_, body) => traverse(body)
        case sa: xt.SameAs =>
          if (!allowed.exists(_ eq sa))
            outOfSubsetError(sa.getPos,
              "`sameAs` can only appear as a top-level conjunct of a postcondition, applied to the result")
          sa.e match {
            case _: xt.FunctionInvocation => ()
            case _: xt.MethodInvocation | _: xt.ApplyLetRec =>
              outOfSubsetError(sa.e.getPos, "`sameAs` must be applied to a call to a top-level function, not a method or a local function")
            case other =>
              outOfSubsetError(other.getPos, "`sameAs` must be applied to a function call, e.g. `sameAs(f(x))`")
          }
          super.traverse(e)
        case _ => super.traverse(e)
      }
    }
    SameAsChecker.traverse(fullBody)

    val paramIds = params.map(_.id).toOrderedSet
    if (allowed.isEmpty) None
    else Some(xt.IsObservationallyEquivalent(allowed.flatMap(_.e match {
      case xt.FunctionInvocation(_, _, args) => args.collect { case v: xt.Variable if paramIds(v.id) => v.id }
      case _ => Seq.empty
    }).distinct))
  }

  private def typeParamSymbols(tdefs: Seq[tpd.TypeDef]): Seq[Symbol] = tdefs.flatMap(_.tpe match {
    case tp @ TypeRef(_, _) =>
      Some(tp.symbol)
    case t =>
      outOfSubsetError(t.typeSymbol.sourcePos, "Unhandled type for parameter: "+t)
      None
  })

  private def extractTypeParams(syms: Seq[Symbol])(using dctx: DefContext): Seq[xt.TypeParameter] = {
    syms.foldLeft((dctx, Seq[xt.TypeParameter]())) { case ((dctx, tparams), sym) =>
      val variance =
        if (sym `is` Covariant) Some(xt.Variance(true))
        else if (sym `is` Contravariant) Some(xt.Variance(false))
        else None

      val bounds = sym.info match {
        case TypeBounds(lo, hi) =>
          val (loType, hiType) = (extractType(lo)(using dctx, sym.sourcePos), extractType(hi)(using dctx, sym.sourcePos))
          if (loType != xt.NothingType() || hiType != xt.AnyType()) Some(xt.Bounds(loType, hiType))
          else None
        case _ => None
      }

      val flags = annotationsOf(sym, ignoreOwner = true)
      val tp = xt.TypeParameter(getIdentifier(sym), flags ++ variance.toSeq ++ bounds).setPos(sym.sourcePos)
      (dctx.copy(tparams = dctx.tparams + (sym -> tp)), tparams :+ tp)
    }._2
  }
    
  // Note: `expectedTpe` is used to check for redundant type checks that can appear in some patterns.
  // For instance, the following expression (assuming a: A and b: B) is a valid pattern:
  //     val (aa: A, bb: B) = (a, b)
  // When we recursively traverse the pattern aa: A and bb: B, we set `expectedTpe` to be `A` and `B` respectively
  // since these type tests are redundant. If we do not do so, we would be falling into an "Unsupported pattern" error.
  // Note that this pattern will be correctly rejected as "Unsupported pattern" (in fact, it cannot be even tested at runtime):
  //     val (aa: B, bb: B) = (a, b)
  private def extractPattern(p: tpd.Tree, expectedTpe: Option[xt.Type], binder: Option[xt.ValDef] = None)(using dctx: DefContext): (xt.Pattern, DefContext) = p match {
    
    case a @ Alternative(subpatterns) =>
      val (patterns, nctx) = subpatterns.map(extractPattern(_, expectedTpe)).unzip
      (xt.AlternativePattern(binder, patterns), dctx)
    
    case b @ Bind(name, t @ Typed(pat, tpt)) =>
      val vd = xt.ValDef(FreshIdentifier(name.toString), extractType(tpt), annotationsOf(b.symbol, ignoreOwner = true)).setPos(b.sourcePos)
      val pctx = dctx.withNewVar(b.symbol -> (() => vd.toVariable))
      extractPattern(t, expectedTpe, Some(vd))(using pctx)

    case b @ Bind(name, pat) =>
      val vd = xt.ValDef(FreshIdentifier(name.toString), extractType(b), annotationsOf(b.symbol, ignoreOwner = true)).setPos(b.sourcePos)
      val pctx = dctx.withNewVar(b.symbol -> (() => vd.toVariable))
      extractPattern(pat, expectedTpe, Some(vd))(using pctx)

    case t @ Typed(Ident(nme.WILDCARD), tpt) =>
      def rec(tpe: xt.Type): (xt.Pattern, DefContext) = tpe match {
        case ct: xt.ClassType =>
          (xt.InstanceOfPattern(binder, ct).setPos(p.sourcePos), dctx)
        case lt if expectedTpe.contains(lt) =>
          (xt.WildcardPattern(binder), dctx)
        case pt: xt.PathType =>
          (xt.InstanceOfPattern(binder, pt), dctx)
        case xt.RefinementType(vd, pred) =>
          val (pat, ctx) = rec(vd.tpe)
          (xt.RefinementPattern(pat, xt.Lambda(Seq(vd), pred)), ctx)
        case lt =>
          outOfSubsetError(p, s"Unsupported pattern: ${p.show}")
      }
      rec(extractType(tpt)(using dctx.setResolveTypes(true)))
    case Ident(nme.WILDCARD) =>
      (xt.WildcardPattern(binder).setPos(p.sourcePos), dctx)

    case s @ Select(_, b) if (s.tpe.widenDealias.typeSymbol `isOneOf` (Case | Module)) || (s.tpe.termSymbol `is` Case) =>
      extractType(s)(using dctx.setResolveTypes(true)) match {
        case ct: xt.ClassType =>
          (xt.ClassPattern(binder, ct, Seq()).setPos(p.sourcePos), dctx)
        // A member object `p.O`
        case xt.PathType(path, ct) =>
          (xt.PathClassPattern(binder, path, ct, Seq()).setPos(p.sourcePos), dctx)
        case _ =>
          outOfSubsetError(p, s"Unsupported pattern: ${p.show}")
      }

    case id @ Ident(_) if id.symbol `isOneOf` (Case | Module) =>
      extractType(id)(using dctx.setResolveTypes(true)) match {
        case ct: xt.ClassType =>
          (xt.ClassPattern(binder, ct, Seq()).setPos(p.sourcePos), dctx)
        case xt.PathType(path, ct) =>
          (xt.PathClassPattern(binder, path, ct, Seq()).setPos(p.sourcePos), dctx)
        case _ =>
          outOfSubsetError(p, s"Unsupported pattern: ${p.show}")
      }

    case ExBigIntPattern(l) =>
      val lit = xt.IntegerLiteral(BigInt(l.const.stringValue))
      (xt.LiteralPattern(binder, lit), dctx)

    // An `Int` literal matched against a `BigInt` compares the values on the JVM, as `==` does
    case ExInt32Literal(i) if expectedTpe.contains(xt.IntegerType()) =>
      (xt.LiteralPattern(binder, xt.IntegerLiteral(BigInt(i))), dctx)

    case ExFloatLiteral(f)   => (xt.LiteralPattern(binder, xt.Float32Literal(f)), dctx)
    case ExDoubleLiteral(f)  => (xt.LiteralPattern(binder, xt.Float64Literal(f)), dctx)
    case ExInt8Literal(i)    => (xt.LiteralPattern(binder, xt.Int8Literal(i)),    dctx)
    case ExInt16Literal(i)   => (xt.LiteralPattern(binder, xt.Int16Literal(i)),   dctx)
    case ExInt32Literal(i)   => (xt.LiteralPattern(binder, xt.Int32Literal(i)),   dctx)
    case ExInt64Literal(i)   => (xt.LiteralPattern(binder, xt.Int64Literal(i)),   dctx)
    case ExBooleanLiteral(b) => (xt.LiteralPattern(binder, xt.BooleanLiteral(b)), dctx)
    case ExUnitLiteral()     => (xt.LiteralPattern(binder, xt.UnitLiteral()),     dctx)
    case ExStringLiteral(s)  => (xt.LiteralPattern(binder, xt.StringLiteral(s)),  dctx)

    case t @ Typed(un@UnApply(f, _, pats), tp) =>
      val subPatTps = resolveUnapplySubPatternsTps(un)
      assert(subPatTps.size == pats.size, s"Got ${subPatTps.size} sub-pattern types but ${pats.size} sub-patterns")
      val (subPatterns, subDctx) = pats.zip(subPatTps).map { case (pat, tp) => extractPattern(pat, Some(tp)) }.unzip
      val nctx = subDctx.foldLeft(dctx)(_ `union` _)

      val sym = f.symbol
      // The `unapply` of a case class is synthetic, also in a companion written by the user
      if (sym.owner.exists && (sym.owner.is(Synthetic) || sym.is(Synthetic)) &&
          sym.owner.companionClass.exists && sym.owner.companionClass.is(Case)) {
        val ct = extractType(tp).stripToplevelRefinement.asInstanceOf[xt.ClassType]
        (classPattern(binder, ct, sym.owner.companionClass, f, subPatterns)(using dctx, p.sourcePos), nctx)
      } else {
        val id = getIdentifier(sym)
        val tps = f match { case TypeApply(un, tps) => tps map extractType case _ => Seq.empty }
        (xt.UnapplyPattern(binder, unapplyReceiver(f), id, tps, subPatterns).setPos(t.sourcePos), nctx)
      }

    case un@UnApply(f, _, pats) =>
      val subPatTps = resolveUnapplySubPatternsTps(un)
      assert(subPatTps.size == pats.size)
      val (subPatterns, subDctx) = pats.zip(subPatTps).map { case (pat, tp) => extractPattern(pat, Some(tp)) }.unzip
      val nctx = subDctx.foldLeft(dctx)(_ `union` _)

      val sym = f.symbol
      if (sym.owner.exists && TupleSymbol.unapply(sym.owner.companionClass).isDefined) {
        (xt.TuplePattern(binder, subPatterns), nctx)
      } else if (sym.owner.exists && (sym.owner.is(Synthetic) || sym.is(Synthetic)) &&
          sym.owner.companionClass.exists && sym.owner.companionClass.is(Case)) {
        val id = getIdentifier(sym.owner.companionClass)
        val tps = f match { case TypeApply(un, tps) => tps map extractType case _ => Seq.empty }
        (classPattern(binder, xt.ClassType(id, tps).setPos(p.sourcePos), sym.owner.companionClass, f, subPatterns)(using dctx, p.sourcePos), nctx)
      } else {
        val id = getIdentifier(sym)
        val tps = f match { case TypeApply(un, tps) => tps map extractType case _ => Seq.empty }
        (xt.UnapplyPattern(binder, unapplyReceiver(f), id, tps, subPatterns).setPos(p.sourcePos), nctx)
      }

    case _ =>
      outOfSubsetError(p, s"Unsupported pattern: ${p.show}")
  }

  /** The receiver of the extractor `f`, if it is the `unapply` method of a member object `p.O`. */
  private def unapplyReceiver(f: tpd.Tree)(using dctx: DefContext): Seq[xt.Expr] = (f match {
    case TypeApply(fun, _) => fun
    case fun => fun
  }) match {
    case Select(qual, _) if isMemberObject(stripInlineMarkers(qual).symbol) => Seq(extractTree(qual))
    // Within the object
    case id: tpd.Ident if isMemberObject(id.symbol.owner) => Seq(extractTree(tpd.This(id.symbol.owner.asClass).withSpan(id.span)))
    case _ => Seq.empty
  }

  /** The pattern `C(subPatterns)` on the case class `cls`, given the `unapply` of its companion,
    * or `p.C(subPatterns)` if `C` is a member class.
    */
  private def classPattern(binder: Option[xt.ValDef], ct: xt.ClassType, cls: Symbol, unapply: tpd.Tree, subPatterns: Seq[xt.Pattern])
                          (using dctx: DefContext, pos: SourcePosition): xt.Pattern = {
    if (!isMemberClass(cls)) xt.ClassPattern(binder, ct, subPatterns).setPos(pos)
    else {
      val fun = unapply match {
        case TypeApply(fun, _) => fun
        case fun => fun
      }
      // `fun` is `p.C.unapply`
      val path = fun.tpe match {
        case TermRef(companion: TermRef, _) => extractPath(companion.prefix)
        case _ => None
      }
      path match {
        case Some(path) => xt.PathClassPattern(binder, path, ct, subPatterns).setPos(pos)
        case None => outOfSubsetError(pos, s"Stainless cannot determine the outer instance of ${cls.name.show} in this pattern")
      }
    }
  }

  private def resolveUnapplySubPatternsTps(un: tpd.UnApply)(using dctx: DefContext): Seq[xt.Type] = {
    def classFieldsAccessors(tpe: Type): Seq[Type] = {
      // We only keep the fields of the constructor (and disregard the inherited ones)
      val fields = tpe.fields.filter { denot =>
        val sym = denot.symbol
        !sym.is(Accessor) && (sym.is(ParamAccessor) || sym.is(CaseAccessor)) && sym.owner == tpe.classSymbol
      }
      // We need to filter out ignored parameter types (e.g., ClassTag)
      fields.map(_.info).filter(tpe => !isIgnoredParameterType(tpe))
    }
    def resolve(resTpe: Type): Seq[xt.Type] = {
      val subPatTps = resTpe match {
        // The return type is Option[T] where T may be a tuple - in which case we flatten it
        case AppliedType(opt, List(underlying)) if opt.typeSymbol == optionClassSym || opt.typeSymbol == optionSymbol =>
          underlying match {
            case at@AppliedType(tr: TypeRef, tps) if TupleSymbol.unapply(tr.classSymbol).isDefined =>
              val AppliedType(_, theTps) = at.dealias: @unchecked
              theTps
            case _ => Seq(underlying)
          }
        // The following two cases are for patterns that do not "return" any value such as None
        case ConstantType(Constant(true)) => Seq.empty
        case _ if resTpe.typeSymbol == defn.BooleanClass => Seq.empty
        // The following two cases are for ADT patterns such as Left/Right .unapply which are typically compiler-generated
        case at@AppliedType(tt@TypeRef(_, _), args) if tt.symbol.isClass =>
          classFieldsAccessors(at)
        case tt@TypeRef(_, _) if tt.symbol.isClass =>
          classFieldsAccessors(tt)
        case _ =>
          outOfSubsetError(un, s"Unsupported pattern: ${un.show}")
      }
      subPatTps.map(extractType(_)(using dctx, un.sourcePos))
    }
    un.fun.tpe match {
      case mt: MethodType => resolve(mt.resultType)
      case tr: TermRef =>
        // If we have a TermRef, this `unapply` method does not take type parameter.
        // We can unveil its underlying type with `info` (and cry if we get something else...)
        tr.info match {
          case mt: MethodType => resolve(mt.resultType)
          case _ =>
            outOfSubsetError(un, s"Unsupported pattern: ${un.show}")
        }
      case _ =>
        outOfSubsetError(un, s"Unsupported pattern: ${un.show}")
    }
  }

  private def extractMatchCase(cd: tpd.CaseDef, expectedType: xt.Type)(using dctx: DefContext): xt.MatchCase = {
    val (recPattern, ndctx) = extractPattern(cd.pat, Some(expectedType))
    val recBody             = extractTree(cd.body)(using ndctx)

    if (cd.guard == tpd.EmptyTree) {
      xt.MatchCase(recPattern, None, recBody).setPos(cd.sourcePos)
    } else {
      val recGuard = extractTree(cd.guard)(using ndctx)
      xt.MatchCase(recPattern, Some(recGuard), recBody).setPos(cd.sourcePos)
    }
  }

  /** Scala throws an exception when it evaluates `???`, so it is an `assert(false)`: it must be unreachable.
    * The bodies of `@extern` definitions are not analysed, there it stays an unknown value. */
  private def missingImplementation(tpe: xt.Type, tr: tpd.Tree)(using dctx: DefContext): xt.Expr = {
    val nt = xt.NoTree(tpe).setPos(tr.sourcePos)
    if (dctx.isExtern) nt
    else xt.Assert(
      xt.BooleanLiteral(false).setPos(tr.sourcePos),
      Some(extraction.methods.AbstractMethods.missingImplementation),
      nt
    ).setPos(tr.sourcePos)
  }

  private def extractTreeOrNoTree(tr: tpd.Tree)(using dctx: DefContext): xt.Expr = {
    try {
      extractTree(tr)
    } catch {
      case e: frontend.UnsupportedCodeException =>
        if (dctx.isExtern) {
          checkNoSpecsRemaining(tr)
          xt.NoTree(extractType(tr)).setPos(tr.sourcePos)
        } else {
          throw e
        }
    }
  }

  private def extractSeq(args: Seq[tpd.Tree])(using dctx: DefContext): Seq[xt.Expr] = args match {
    case Seq(SeqLiteral(es, _)) =>
      es.map(extractTree)
    case Seq(Typed(SeqLiteral(es, _), tpt)) if tpt.tpe.typeSymbol == defn.RepeatedParamClass =>
      es.map(extractTree)
    case _ =>
      args.map(extractTree)
  }

  /** Dotty's inliner keeps a reference to the enclosing object `O` of an inlined method when `O`
   *  contains opaque type aliases (see `Inliner.canElideThis`), and exposes these aliases through
   *  a refined "opaque proxy" (see `Inliner.addOpaqueProxies`):
   *
   *    val $proxy1: O.type{type T = R} = O.$asInstanceOf[O.type{type T = R}]
   *    val O$_this: ($proxy1 : O.type{type T = R}) = $proxy1
   *
   *  In the inlined code, types are then expressed relative to these proxies (`O$_this.C[X]`),
   *  members of `O` are selected on them (`O$_this.f(x)`) and value arguments whose type mentions
   *  `O` are cast to the intersection `A & A[O := $proxy1]`.
   *
   *  Objects have no instances in Stainless (their members are extracted as top-level definitions),
   *  so we substitute the proxies by `O` itself and drop their bindings, just like the inliner does
   *  for the result type of the inlined call (see `Inliner.mapBackToOpaques`). The intersections
   *  then become redundant and are simplified away.
   */
  private def substituteModuleProxies(bindings: List[tpd.Tree], expansion: tpd.Tree): (List[tpd.Tree], tpd.Tree) = {
    // The reference `O` that an inliner proxy binding stands for, if it is one
    def proxiedRef(vd: tpd.ValDef): Option[TermRef] = vd.symbol.termRef match {
      // val $proxy1: O.type{type T = R} = O.$asInstanceOf[O.type{type T = R}]
      case OpaqueProxy(ref) => Some(ref)
      // val O$_this: ($proxy1 : O.type{type T = R}) = $proxy1
      case _ if vd.symbol.is(InlineProxy) => vd.symbol.info match {
        case OpaqueProxy(ref) => Some(ref)
        case _ => None
      }
      case _ => None
    }
    val proxies: Map[Symbol, TermRef] = bindings.collect {
      case vd: tpd.ValDef => proxiedRef(vd).map(vd.symbol -> _)
    }.flatten.toOrderedMap

    if (proxies.isEmpty) (bindings, expansion)
    else {
      val typeMap = new TypeMap {
        // Also map the prefixes of static types such as `$proxy1.C`
        override def stopAt = StopAt.Package
        def apply(tp: Type): Type = tp match {
          case tr: TermRef if proxies.contains(tr.symbol) => proxies(tr.symbol)
          case _ => mapOver(tp)
        }
        // `A & A[O := $proxy1]` becomes `A & A`: simplify it to `A`
        override protected def derivedAndType(tp: AndType, tp1: Type, tp2: Type): Type = tp1 & tp2
      }
      // Mapping a block also gives the remaining local bindings symbols with mapped types, and
      // `TreeTypeMap` re-creates the references whose type changed (`Ident($proxy1)` becomes `O`)
      val block = tpd.Block(bindings.filterNot(b => proxies.contains(b.symbol)), expansion)
      val Block(bindings1, expansion1) = new TreeTypeMap(typeMap = typeMap).transform(block): @unchecked
      (bindings1, expansion1)
    }
  }

  private def extractBlock(es: List[tpd.Tree])(using dctx: DefContext): xt.Expr = {
    val fctx = es.collect {
      case ExFunctionDef(sym, tparams, vparams, tpt, rhs) => (sym, tparams, vparams)
    }.foldLeft(dctx) { case (dctx, (sym, tparams, vparams)) =>
      val extparams = typeParamSymbols(tparams)
      val ntparams = extractTypeParams(extparams)(using dctx)
      val nctx = dctx.copy(tparams = dctx.tparams ++ (extparams zip ntparams))

      val tparamDefs = ntparams.map(tp => xt.TypeParameterDef(tp).copiedFrom(tp))

      val tpe = xt.FunctionType(
        vparams.map { param =>
          val tpe = stainlessType(param.tpe)(using nctx, param.tpt.sourcePos)
          param.tpt match {
            case ByNameTypeTree(_) => xt.FunctionType(Seq(), tpe).setPos(param.tpt.sourcePos)
            case _ => tpe
          }
        },
        stainlessType(sym.info.finalResultType)(using nctx, sym.sourcePos)
      ).setPos(sym.sourcePos)

      dctx.withLocalFun(sym, getIdentifier(sym), tparamDefs, tpe)
    }

    val (vds, vctx) = es.collect {
      case v @ ValDef(name, tpt, _) => (v.symbol, name, tpt)
    }.foldLeft((OrderedMap.empty[Symbol, xt.ValDef], fctx)) { case ((vds, dctx), (sym, name, tpt)) =>
      if (sym `is` Mutable) {
        val vd = xt.VarDef(FreshIdentifier(name.toString), extractType(tpt)(using dctx), annotationsOf(sym, ignoreOwner = true)).setPos(sym.sourcePos)
        (vds + (sym -> vd), dctx.withNewMutableVar((sym, () => vd.toVariable)))
      } else {
        val laziness = if (sym `is` Lazy) Some(xt.Lazy) else None
        val vd = xt.ValDef(FreshIdentifier(name.toString), extractType(tpt)(using dctx), annotationsOf(sym, ignoreOwner = true) ++ laziness).setPos(sym.sourcePos)
        (vds + (sym -> vd), dctx.withNewVar((sym, () => vd.toVariable)))
      }
    }

    val (lcds, cctx) = es.collect {
      case cd @ ExClassDef() => cd
    }.foldLeft((OrderedMap.empty[Symbol, xt.LocalClassDef], vctx)) { case ((lcds, dctx), cd) =>
      val (xcd, methods, typeDefs, memberClasses) = extractClass(cd)(using dctx)
      if (memberClasses.nonEmpty)
        outOfSubsetError(cd, "Stainless does not support classes nested in local classes")
      val lcd = xt.LocalClassDef(xcd, methods, typeDefs)
      (lcds + (cd.symbol -> lcd), dctx.withLocalClass(lcd))
    }

    def recOrNoTree(es: List[tpd.Tree]): xt.Expr = {
      try {
        rec(es)
      } catch {
        case e: frontend.UnsupportedCodeException =>
          if (dctx.isExtern) {
            es.foreach(checkNoSpecsRemaining)
            xt.NoTree(extractType(es.last)).setPos(es.last.sourcePos)
          } else {
            throw e
          }
      }
    }

    def rec(es: List[tpd.Tree]): xt.Expr = es match {
      case Nil => xt.UnitLiteral()

      case (i: tpd.Import) :: xs => recOrNoTree(xs)

      case (e @ ExAssertExpression(contract, oerr, isStatic)) :: xs =>
        def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x

        val contr = extractTree(contract)(using cctx)
        val b = contr match {
          // If we encounter an assert(false) as the last statement, we can refine the return type to Nothing by
          // having the body of the xt.Assert to be a NoTree of Nothing.
          case xt.BooleanLiteral(false) if xs.isEmpty =>
            xt.NoTree(xt.NothingType())
          case _ => recOrNoTree(xs)
        }
        xt.Assert(wrap(contr), oerr, b).setPos(e.sourcePos)

      case (e @ ExRequiredExpression(contract, isStatic)) :: xs =>
        def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x

        val pre = extractTree(contract)(using cctx)
        val b   = recOrNoTree(xs)
        xt.Require(wrap(pre), b).setPos(e.sourcePos)

      // Extracted as flags of the enclosing function, see `extractRequireWitnesses`
      case ExRequireWitnessExpression(_) :: xs => recOrNoTree(xs)

      case (e @ ExDecreasesExpression(ranks)) :: xs =>
        val measure = xt.tupleWrap(ranks.map(extractTree(_)(using cctx)))
        val b       = recOrNoTree(xs)
        xt.Decreases(measure, b).setPos(e.sourcePos)

      case (e @ ExReadsExpression(objs)) :: xs =>
        xt.Reads(extractTree(objs)(using cctx), recOrNoTree(xs)).setPos(e.sourcePos)

      case (e @ ExModifiesExpression(objs)) :: xs =>
        xt.Modifies(extractTree(objs)(using cctx), recOrNoTree(xs)).setPos(e.sourcePos)

      case (d @ ExFunctionDef(sym, tparams, params, ret, b)) :: xs =>
        val (id, tdefs, _) = cctx.localFuns(sym)
        val fd = extractFunction(sym, d, tparams, params, b, typeParams = Some(tdefs.map(_.tp)))(using cctx)
        val letRec = xt.LocalFunDef(id, tdefs, fd.params, fd.returnType, fd.fullBody, fd.flags).setPos(d.sourcePos)

        recOrNoTree(xs) match {
          case xt.LetRec(defs, body) => xt.LetRec(letRec +: defs, body).setPos(d.sourcePos)
          case other => xt.LetRec(Seq(letRec), other).setPos(d.sourcePos)
        }

      case (cd @ ExClassDef()) :: xs =>
        val lcd = lcds(cd.symbol)

        // Drop companion object and/or synthetic modules Dotty inserts after local class declarations
        val rest = xs.dropWhile(x => x.symbol.is(Synthetic) && x.symbol.is(Module))
        recOrNoTree(rest) match {
          case xt.LetClass(defs, body) => xt.LetClass(lcd +: defs, body).setPos(cd.sourcePos)
          case other => xt.LetClass(Seq(lcd), other).setPos(cd.sourcePos)
        }

      case (v @ ValDef(name, tpt, _)) :: xs =>
        // The value of an `@extern` variable is not analysed
        val vctx = cctx.withExtern(vds(v.symbol).flags contains xt.Extern)
        if (v.symbol `is` Mutable) {
          xt.LetVar(vds(v.symbol), extractTree(v.rhs)(using vctx), recOrNoTree(xs)).setPos(v.sourcePos)
        } else {
          xt.Let(vds(v.symbol), extractTree(v.rhs)(using vctx), recOrNoTree(xs)).setPos(v.sourcePos)
        }

      case x :: Nil =>
        extractTree(x)(using cctx)

      case (x @ Block(_, _)) :: rest =>
        val re = recOrNoTree(rest)
        val (elems, last) = re match {
          case xt.Block(elems, last) => (elems, last)
          case e => (Seq(), e)
        }

        extractTree(x)(using cctx) match {
          case xt.Decreases(m, b) => xt.Decreases(m, xt.Block(b +: elems, last).setPos(re)).setPos(x.sourcePos)
          case xt.Require(pre, b) => xt.Require(pre, xt.Block(b +: elems, last).setPos(re)).setPos(x.sourcePos)
          case xt.Reads(objs, b) => xt.Reads(objs, xt.Block(b +: elems, last).setPos(re)).setPos(x.sourcePos)
          case xt.Modifies(objs, b) => xt.Modifies(objs, xt.Block(b +: elems, last).setPos(re)).setPos(x.sourcePos)
          case b => xt.Block(b +: elems, last).setPos(x.sourcePos)
        }

      case x :: rest =>
        recOrNoTree(rest) match {
          case xt.Block(elems, last) =>
            xt.Block(extractTree(x)(using cctx) +: elems, last).setPos(x.sourcePos)
          case e =>
            xt.Block(Seq(extractTree(x)(using cctx)), e).setPos(x.sourcePos)
        }
    }

    recOrNoTree(es)
  }


  private def extractArgs(tps: List[Type], args: Seq[tpd.Tree])(using dctx: DefContext): Seq[xt.Expr] = {
    assert(args.size == tps.size)
    (args zip tps).filter {
      case (_, tpe) => !isIgnoredParameterType(tpe)
    }.map {
      case (arg, ExprType(_)) => xt.Lambda(Seq(), extractTree(arg)).setPos(arg.sourcePos)
      case (arg, _) => extractTree(arg)
    }
  }

  private def extractArgs(sym: Symbol, args: Seq[tpd.Tree])(using dctx: DefContext): Seq[xt.Expr] = {
    extractArgs(sym.info.paramInfoss.flatten, args)
  }

  def stripAnnotationsExceptStrictBV(tpe: xt.Type): xt.Type = tpe match {
    case xt.AnnotatedType(tp, flags) if flags.contains(xt.StrictBV) =>
      xt.AnnotatedType(stripAnnotationsExceptStrictBV(tp), Seq(xt.StrictBV))
    case xt.AnnotatedType(tp, _) =>
      stripAnnotationsExceptStrictBV(tp)
    case _ => tpe
  }

  /** Extracts `math.max` or `math.min` on floating point numbers with their JVM semantics: NaN when
    * either argument is NaN, and -0.0 ordered below +0.0. Inox's FPMax and FPMin follow SMT-LIB instead,
    * which only returns NaN when both arguments are NaN, and may return either zero for two zeros.
    */
  private def extractFPMinMax(lhs: tpd.Tree, rhs: tpd.Tree, pos: SourcePosition, max: Boolean)
                             (using dctx: DefContext): xt.Expr = {
    val a = xt.ValDef.fresh("a", extractType(lhs)).setPos(pos)
    val b = xt.ValDef.fresh("b", extractType(rhs)).setPos(pos)
    val (av, bv) = (a.toVariable, b.toVariable)
    // among two zeros, max picks `a` unless it is -0.0, and min picks `a` if it is -0.0
    val zeros =
      if (max) xt.IfExpr(xt.FPIsNegative(av).setPos(pos), bv, av).setPos(pos)
      else xt.IfExpr(xt.FPIsNegative(av).setPos(pos), av, bv).setPos(pos)
    val op = if (max) xt.FPMax(av, bv).setPos(pos) else xt.FPMin(av, bv).setPos(pos)
    xt.Let(a, extractTree(lhs),
      xt.Let(b, extractTree(rhs),
        xt.IfExpr(xt.FPIsNaN(av).setPos(pos), av,
          xt.IfExpr(xt.FPIsNaN(bv).setPos(pos), bv,
            xt.IfExpr(xt.And(xt.FPIsZero(av).setPos(pos), xt.FPIsZero(bv).setPos(pos)).setPos(pos), zeros, op).setPos(pos)
          ).setPos(pos)
        ).setPos(pos)
      ).setPos(pos)
    ).setPos(pos)
  }

  private def extractTree(tr: tpd.Tree)(using dctx: DefContext): xt.Expr = (tr match {
    case SingletonTypeTree(tree) => extractTree(tree)

    // A member object `p.O`
    case t: tpd.RefTree if t.symbol.isTerm && isMemberObject(t.symbol) =>
      extractMemberObject(t, t.symbol)

    case ExExportedSymbol(path, recv0, tps, args) =>
      def ownerType(sym: Symbol): xt.ClassType | xt.LocalClassType = {
        stripAnnotationsExceptStrictBV(extractType(sym.owner.typeRef)(using dctx.setResolveTypes(true), tr.sourcePos)) match {
          case ct: (xt.ClassType | xt.LocalClassType) => ct
          case _ => outOfSubsetError(tr, s"Stainless does not support use of exported symbol in this context:\n${tr.show}")
        }
      }
      def mkSelection(recv: xt.Expr, sym: Symbol): xt.Expr = {
        // Selection across exported symbol that works whether the class
        // is abstract (method invocation) or concrete (field selection).
        // Inspired by `extractCall`
        val ct = ownerType(sym)
        val isCtorField = (sym `is` CaseAccessor) || (sym `is` ParamAccessor)
        val isNonCtorField = sym.isField && !isCtorField
        assert(isCtorField || isNonCtorField)
        if (isCtorField) {
          // Class is concrete, so this is a simple field selection
          classSelector(ct, recv, getIdentifier(sym)).setPos(tr.sourcePos)
        } else {
          // Class is abstract, so we must issue a method call *using* `getFieldAccessorIdentifier`
          methodInvocation(ct, recv, getFieldAccessorIdentifier(sym), Seq.empty, Seq.empty).setPos(tr.sourcePos)
        }
      }

      val last = path.last
      val isCtorField = (last `is` CaseAccessor) || (last `is` ParamAccessor)
      val isNonCtorField = last.isField && !isCtorField
      val recRecv0 = extractTree(recv0)
      if (isCtorField) {
        // Class is concrete, however assignment of fields is done through the setter (e.g. `myField_=`),
        // therefore, we must use the underlying symbol in such case.
        assert(tps.isEmpty && args.size <= 1)
        val isSetter = last.name.isSetterName
        val newPath = {
          if (isSetter) path.init
          else path.init :+ last.underlyingSymbol
        }
        val recv = newPath.foldLeft(recRecv0)(mkSelection)
        if (isSetter) xt.FieldAssignment(recv, getIdentifier(last.underlyingSymbol), extractTree(args.head)).setPos(tr.sourcePos)
        else recv
      } else {
        // Either a normal method, an abstract class field selection or an abstract class field assignment.
        // The latter two are distinguished by `isNonCtorField` being true.
        // If so, we use `getFieldAccessorIdentifier` to get the right Stainless symbol.
        val ct = ownerType(last)
        val recv = path.init.foldLeft(recRecv0)(mkSelection)
        val iden = {
          if (isNonCtorField) getFieldAccessorIdentifier(last)
          else getIdentifier(last)
        }
        val recArgs = extractArgs(last, args)
        val recTps = tps.map(extractType)
        methodInvocation(ct, recv, iden, recTps, recArgs).setPos(tr.sourcePos)
      }

    case ExLambda(vparams, rhs) =>
      val vds = vparams map (vd => xt.ValDef(
        FreshIdentifier(vd.symbol.name.toString),
        extractType(vd.tpt),
        annotationsOf(vd.symbol)
      ).setPos(vd.sourcePos))

      assert(vds.size == vparams.size)
      xt.Lambda(vds, extractTree(rhs)(using dctx.withNewVars((vparams zip vds).map {
        case (v, vd) => v.symbol -> (() => vd.toVariable)
      })))

    case Block(es, e) =>
      val b = extractBlock(es :+ e)
      xt.exprOps.flattenBlocks(b)

    case Try(body, cses, fin) =>
      val rb = extractTree(body)
      val rc = cses.map(cd => extractMatchCase(cd, extractType(body)))
      xt.Try(rb, rc, if (fin == tpd.EmptyTree) None else Some(extractTree(fin)))

    case Return(e, _) => xt.Return(extractTree(e))

    case Apply(ex, Seq(arg)) if ex.symbol == defn.throwMethod =>
      xt.Throw(extractTree(arg))

    // Note: this extractor must be put before the `Inlined` case to catch inlined assert.
    case ExAssertExpression(contract, oerr, isStatic) =>
      def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x
      val contr = extractTree(contract)
      val body = contr match {
        // If we encounter an assert(false), we can generate a NoTree of Nothing for the body.
        // This is especially useful if this assert happens to be the last statement, as we may refine
        // the return type of the branch or the function to Nothing
        case xt.BooleanLiteral(false) =>
          xt.NoTree(xt.NothingType())
        case _ => xt.UnitLiteral()
      }
      xt.Assert(wrap(contr), oerr, body.setPos(tr.sourcePos))

    case ExRequiredExpression(contract, isStatic) =>
      def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x
      xt.Require(wrap(extractTree(contract)), xt.UnitLiteral().setPos(tr.sourcePos))

    // Extracted as flags of the enclosing function, see `extractRequireWitnesses`
    case ExRequireWitnessExpression(_) =>
      xt.UnitLiteral().setPos(tr.sourcePos)

    case ExReadsExpression(objs) =>
      xt.Reads(extractTree(objs), xt.UnitLiteral().setPos(tr.sourcePos))

    case ExModifiesExpression(objs) =>
      xt.Modifies(extractTree(objs), xt.UnitLiteral().setPos(tr.sourcePos))

    case ExEnsuredExpression(body, contract, isStatic) =>
      def wrap(x: xt.Expr) = if (isStatic) xt.Annotated(x, Seq(xt.Ghost)).setPos(x) else x

      val post = extractTree(contract)
      val b = extractTreeOrNoTree(body)

      xt.Ensuring(b, post match {
        case l: xt.Lambda => l.copy(body = wrap(l.body)).copiedFrom(l)
        case other =>
          val tpe = extractType(tr)
          val vd = xt.ValDef.fresh("res", tpe).setPos(post)
          xt.Lambda(Seq(vd), wrap(extractType(contract) match {
            case xt.BooleanType() => post
            case _ => xt.Application(other, Seq(vd.toVariable)).setPos(post)
          })).setPos(post)
      })

    case ExThrowingExpression(body, contract) =>
      val pred = extractTree(contract)
      val b = extractTreeOrNoTree(body)

      xt.Throwing(b, pred match {
        case l: xt.Lambda => l
        case other =>
          val tpe = extractType(exceptionSym.info)(using dctx, contract.sourcePos)
          val vd = xt.ValDef.fresh("res", tpe).setPos(other)
          xt.Lambda(Seq(vd), xt.Application(other, Seq(vd.toVariable)).setPos(other)).setPos(other)
      })

    case t @ ExHoldsWithProofExpression(body, ExMaybeBecauseExpressionWrapper(proof)) =>
      val vd = xt.ValDef.fresh("holds", xt.BooleanType().setPos(tr.sourcePos)).setPos(tr.sourcePos)
      val p = extractTreeOrNoTree(proof)
      val and = xt.And(p, vd.toVariable).setPos(tr.sourcePos)
      val post = xt.Lambda(Seq(vd), and).setPos(tr.sourcePos)
      val b = extractTreeOrNoTree(body)
      xt.Ensuring(b, post).setPos(post)

    case t @ ExHoldsExpression(body) =>
      val vd = xt.ValDef.fresh("holds", xt.BooleanType().setPos(tr.sourcePos)).setPos(tr.sourcePos)
      val post = xt.Lambda(Seq(vd), vd.toVariable).setPos(tr.sourcePos)
      val b = extractTreeOrNoTree(body)
      xt.Ensuring(b, post).setPos(post)

    // If the because statement encompasses a holds statement
    case t @ ExBecauseExpression(ExHoldsExpression(body), proof) =>
      val vd = xt.ValDef.fresh("holds", xt.BooleanType().setPos(tr.sourcePos)).setPos(tr.sourcePos)
      val p = extractTree(proof)
      val and = xt.And(p, vd.toVariable).setPos(tr.sourcePos)
      val post = xt.Lambda(Seq(vd), and).setPos(tr.sourcePos)
      val b = extractTreeOrNoTree(body)
      xt.Ensuring(b, post).setPos(post)

    case ExPasses(in, out, cases) =>
      val ine = extractTree(in)
      val oute = extractTree(out)
      val rc = cases.map(cd => extractMatchCase(cd, extractType(in)))

      xt.Passes(ine, oute, rc)

    case t @ ExBigLengthExpression(input) =>
      xt.StringLength(extractTree(input))

    case t @ ExBigSubstringExpression(input, start) =>
      val in = extractTree(input)
      val st = extractTree(start)
      val vd = xt.ValDef.fresh("s", xt.StringType().setPos(t.sourcePos), true).setPos(t.sourcePos)
      xt.Let(vd, in, xt.SubString(vd.toVariable, st, xt.StringLength(vd.toVariable).setPos(t.sourcePos)).setPos(t.sourcePos))

    case t @ ExBigSubstring2Expression(input, start, end) =>
      val in = extractTree(input)
      val st = extractTree(start)
      val en = extractTree(end)
      xt.SubString(in, st, en)

    case ExArrayLiteral(tpe, args) =>
      xt.FiniteArray(extractSeq(args), extractType(tpe)(using dctx, tr.sourcePos))

    case s @ ExCaseObject(sym) =>
      extractType(s) match {
        case ct: xt.ClassType => xt.ClassConstructor(ct, Seq.empty)
        case tpe => outOfSubsetError(tr, "Unexpected class constructor type: " + tpe)
      }

    case ExTuple(args) =>
      xt.Tuple(args.map(extractTree))

    case ExOldExpression(e) => xt.Old(extractTree(e))

    case ExSameAsExpression(e) => xt.SameAs(extractTree(e))

    case ExSnapshotExpression(e) => xt.Snapshot(extractTree(e))

    case ExFreshCopyExpression(t) => xt.FreshCopy(extractTree(t))

    case ExErrorExpression(str, tpt) => xt.Error(extractType(tpt), str)

    case ExTupleExtract(tuple, i) =>
      xt.TupleSelect(extractTree(tuple), i)

    /**
     * XLang Extractors
     */

    case a @ Assign(id @ Ident(_), rhs) =>
      dctx.mutableVars.get(id.symbol) match {
        case Some(fun) =>
          xt.Assignment(fun().setPos(id.sourcePos), extractTree(rhs))

        case None => id.tpe match {
          case TermRef(tt: ThisType, _) =>
            val thiss = extractType(tt)(using dctx, id.sourcePos) match {
              case ct: xt.ClassType => xt.This(ct)
              case lct: xt.LocalClassType => xt.LocalThis(lct)
            }
            xt.FieldAssignment(thiss.setPos(id.sourcePos), getIdentifier(id.symbol), extractTree(rhs))

          case _ =>
            outOfSubsetError(a, "Undeclared variable.")
        }
      }

    case a @ ExAssign(sym, lhs, rhs) =>
      import dotty.tools.dotc.core.NameOps._
      val isCtorField = (sym `is` CaseAccessor) || (sym `is` ParamAccessor)
      if (isCtorField) {
        xt.FieldAssignment(extractTree(lhs), getIdentifier(sym), extractTree(rhs))
      } else {
        // Note: we do not need to use getFieldAccessorIdentifier here because there is already a
        // Dotty Symbol for the field setter (e.g. def myField_=), so it can be mapped to its stainless.SymbolIdentifier
        // without ambiguity
        val setterName = sym.underlyingSymbol.name.asTermName.setterName
        val d = sym.owner.info.decl(setterName)
        val setterSymbol = d.suchThat(_.info.firstParamTypes.nonEmpty).symbol

        extractType(lhs)(using dctx.setResolveTypes(true)) match {
          case ct: xt.ClassType =>
            xt.MethodInvocation(extractTree(lhs), getIdentifier(setterSymbol), Seq.empty, Seq(extractTree(rhs))).setPos(a.sourcePos)

          case lct: xt.LocalClassType =>
            val lcd = dctx.localClasses(lct.id)
            val id = getIdentifier(setterSymbol)
            val funType = xt.FunctionType(Seq(extractType(rhs)), xt.UnitType())
            xt.LocalMethodInvocation(
              extractTree(lhs),
              xt.ValDef(id, funType).toVariable,
              Seq.empty,
              Seq.empty,
              Seq(extractTree(rhs))
            ).setPos(a.sourcePos)
        }
      }

    case wh @ ExWhile(cond, body, invOpt, weakInvOpt, inline, opaque) =>
      val inlineFlag = if (inline) Some(xt.InlineOnce) else None
      val opaqueFlag = if (opaque) Some(xt.Opaque) else None
      val flags = inlineFlag.toSeq ++ opaqueFlag
      xt.While(extractTree(cond), extractTree(body), invOpt.map(extractTree), weakInvOpt.map(extractTree), flags)

    case ExUnwrapped(tree) if tree ne tr => extractTree(tree)

    case ExBigIntLiteral(Literal(cnst)) =>
      xt.IntegerLiteral(BigInt(cnst.stringValue))

    // `BigInt(x)` on a non-literal `Int`/`Long` denotes the integer represented by that bitvector
    case ExBigIntLiteral(arg) if hasIntOrLongType(arg) =>
      xt.BVToInt(extractTree(arg)).setPos(tr.sourcePos)

    case ExBigIntLiteral(_) => outOfSubsetError(tr, "Only literal, Int or Long arguments are allowed for BigInt.")

    // The implicit conversion of an `Int` or a `Long` to `BigInt` is the same as `BigInt(t)`
    case ExIntToBigInt(t) => extractTree(t) match {
      case xt.Int32Literal(n) => xt.IntegerLiteral(BigInt(n))
      case xt.Int64Literal(n) => xt.IntegerLiteral(BigInt(n))
      case e => xt.BVToInt(e).setPos(tr.sourcePos)
    }

    case ExUnsignedMinMax(size, isMax) =>
      xt.BVLiteral(false, if (isMax) BigInt(2).pow(size) - 1 else BigInt(0), size)

    case ExUnsignedExtensionCall(sym, receiver, args) =>
      extractCall(tr, Some(receiver), sym, Seq.empty, args)

    case ExWrapping(tree) =>
      val body = extractTree(tree)(using dctx.setWrappingArithmetic(true))
      xt.Annotated(body, Seq(xt.Wrapping))

    case ExRealLiteral(args) => args.map(extractTree) match {
      case Seq(xt.IntegerLiteral(n), xt.IntegerLiteral(d)) => xt.FractionLiteral(n, d)
      case Seq(xt.IntegerLiteral(n)) => xt.FractionLiteral(n, 1)
      case _ => outOfSubsetError(tr, "Real not built from literals")
    }

    case ExFloatLiteral(f) => xt.Float32Literal(f)
    case ExDoubleLiteral(f) => xt.Float64Literal(f)
    case ExInt8Literal(v)  => xt.Int8Literal(v)
    case ExInt16Literal(v) => xt.Int16Literal(v)
    case ExInt32Literal(v) => xt.Int32Literal(v)
    case ExInt64Literal(v) => xt.Int64Literal(v)
    case ExUnitLiteral() => xt.UnitLiteral()
    case ExBooleanLiteral(v) => xt.BooleanLiteral(v)
    case ExCharLiteral(c) => xt.CharLiteral(c)
    case ExStringLiteral(s) => xt.StringLiteral(s)

    case ExEffectivelyLiteral(lit) => extractTree(lit)

    case ExIdentity(body) => extractTree(body)

    case Apply(TypeApply(ExSymbol("scala", "Predef$", "locally"), _), Seq(body)) =>
      extractTree(body)

    case ExTyped(ExSymbol("scala", "Predef$", "$qmark$qmark$qmark" | "???"), tpe) =>
      missingImplementation(extractType(tpe), tr)

    case ExSymbol("scala", "Predef$", "$qmark$qmark$qmark" | "???") =>
      missingImplementation(extractType(tr), tr)

    // The body of an abstract method that has a specification. The `AbstractMethods` phase checks that
    // it is the body of a method of an abstract class, which the concrete subclasses must then override.
    case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "AbstractMethodBody"), Seq(tpt)), Seq()) =>
      xt.NoTree(extractType(tpt)).setPos(tr.sourcePos)

    case ExSkolemTerm(name) => skolemError(tr.sourcePos)

    case Typed(e, _) =>
      extractTree(e)

    case Inlined(call, members, body) =>
      def rec(expr: xt.Expr): xt.Expr = expr match {
        case xt.Let(vd, e, b) => xt.Let(vd, e, rec(b)).copiedFrom(expr)
        case xt.LetRec(fds, b) => xt.LetRec(fds, rec(b)).copiedFrom(expr)
        case xt.Decreases(_, _) =>
          outOfSubsetError(tr, "No measure should be specified on inlined functions")
        case xt.Require(pre, b) =>
          xt.Assert(pre, Some("Inlined precondition"), rec(b)).copiedFrom(expr)
        case xt.Ensuring(b, xt.Lambda(Seq(vd), post)) =>
          xt.Let(vd, rec(b), xt.Assume(post, vd.toVariable).copiedFrom(expr)).copiedFrom(expr)
        case xt.NoTree(_) =>
          outOfSubsetError(tr, "Can't inline empty body")
        case _ => expr
      }

      val (bindings, expansion) = substituteModuleProxies(members, body)
      rec(extractBlock(bindings :+ expansion))

    case ExChooseExpression(tpt, pred) =>
      reporter.warning(tr.sourcePos, "`choose` expressions may be unsafe due to difficulty in checking their realizability automatically")
      extractTree(pred) match {
        case xt.Lambda(Seq(vd), body) => xt.Choose(vd, body)
        case e => extractType(tpt) match {
          case xt.FunctionType(Seq(argType), xt.BooleanType()) =>
            val vd = xt.ValDef.fresh("x", argType, true).setPos(pred.sourcePos)
            xt.Choose(vd, xt.Application(e, Seq(vd.toVariable)).setPos(pred.sourcePos))
          case _ => outOfSubsetError(tr, "Expected choose to take a function-typed predicate")
        }
      }

    case ExSwapExpression(array1, index1, array2, index2) =>
      xt.Swap(extractTree(array1), extractTree(index1), extractTree(array2), extractTree(index2))

    case ExCellSwapExpression(cell1, cell2) => xt.CellSwap(extractTree(cell1), extractTree(cell2))

    case ExForallExpression(fun) =>
      extractTree(fun) match {
        case l: xt.Lambda => xt.Forall(l.params, l.body).setPos(l)
        case pred => extractType(fun) match {
          case xt.FunctionType(from, to) =>
            val args = from.map(tpe => xt.ValDef(FreshIdentifier("x", true), tpe).setPos(pred))
            xt.Forall(args, xt.Application(pred, args.map(_.toVariable)).setPos(pred))
          case _ =>
            outOfSubsetError(tr, "Unsupported forall definition: " + tr)
        }
      }

    case ExMutableMapWithDefault(tptFrom, tptTo, default) =>
      xt.MutableMapWithDefault(extractType(tptFrom), extractType(tptTo), extractTree(default))

    case ExFiniteMap(tptFrom, tptTo, args) =>
      val to = extractType(tptTo)
      val pairs = extractSeq(args) map {
        case xt.Tuple(Seq(key, value)) => key -> value
        case e => (xt.TupleSelect(e, 1).setPos(e), xt.TupleSelect(e, 2).setPos(e))
      }

      val somePairs = pairs.map { case (key, value) =>
        key -> xt.ClassConstructor(
          xt.ClassType(getIdentifier(someSymbol), Seq(to)).setPos(value),
          Seq(value)
        ).setPos(value)
      }

      val dflt = xt.ClassConstructor(
        xt.ClassType(getIdentifier(noneSymbol), Seq(to)).setPos(tr.sourcePos),
        Seq.empty
      ).setPos(tr.sourcePos)

      val optTo = xt.ClassType(getIdentifier(optionSymbol), Seq(to))
      xt.FiniteMap(somePairs, dflt, extractType(tptFrom), optTo)

    case ExFiniteSet(tpt, args) =>
      xt.FiniteSet(extractSeq(args), extractType(tpt))

    case ExFiniteBag(tpt, args) =>
      xt.FiniteBag(extractSeq(args).map {
        case xt.Tuple(Seq(key, value)) => key -> value
        case e => (xt.TupleSelect(e, 1).setPos(e), xt.TupleSelect(e, 2).setPos(e))
      }, extractType(tpt))

    // `new X(...)` for a Java exception `X` builds its Stainless version, with the message of the arguments
    case ExClassConstruction(tpe, args) if javaExceptions.contains(tpe.classSymbol) =>
      val cls = javaExceptions(tpe.classSymbol)
      xt.ClassConstructor(xt.ClassType(getIdentifier(cls), Seq.empty).setPos(tr.sourcePos), Seq(extractExceptionMessage(args, tr.sourcePos)))

    // `getMessage` of `java.lang.Throwable` is the one of `stainless.lang.Exception`
    case ExCall(Some(rec), sym, Seq(), Seq()) if sym.name == termName("getMessage") && sym.owner == defn.ThrowableClass =>
      xt.MethodInvocation(extractTree(rec), getIdentifier(exceptionSym.info.decl(termName("getMessage")).symbol), Seq.empty, Seq.empty)

    case ExClassConstruction(tpe, args) if isMemberClass(tpe.classSymbol) =>
      given SourcePosition = tr.sourcePos
      val cls = tpe.classSymbol
      extractType(tpe).stripToplevelRefinement match {
        case ct: xt.ClassType =>
          val outer = extractPath(typePrefix(tpe)).getOrElse(
            outOfSubsetError(tr, s"Stainless cannot determine the outer instance of ${cls.name.show} in ${tr.show}"))
          xt.PathClassConstructor(outer, ct, args map extractTree)
        case _ => outOfSubsetError(tr, "Unexpected constructor " + tr.show + "   " + tpe.show)
      }

    case ExClassConstruction(tpe, args) =>
      extractType(tpe)(using dctx, tr.sourcePos) match {
      case lct: xt.LocalClassType => xt.LocalClassConstructor(lct, args map extractTree)
      case ct: xt.ClassType => xt.ClassConstructor(ct, args map extractTree)
      case tt: xt.TupleType => xt.Tuple(args map extractTree)
      case at: xt.ArrayType if args.size == 1 && extractType(args.head.tpe)(using dctx.setResolveTypes(true), tr.sourcePos) == xt.Int32Type() =>
        mkZeroForPrimitive(at.base) match {
          case Some(zero) =>
            val recArg = extractTree(args.head)
            xt.LargeArray(OrderedMap.empty, zero, recArg, at.base)
          case None =>
            outOfSubsetError(tr, s"Cannot use array constructor for non-primitive type ${at.base}\nHint: you may use `Array.fill` instead")
        }
      case _ => outOfSubsetError(tr, "Unexpected constructor " + tr.show + "   " + tpe.show)
    }

    case ExNot(e)    => xt.Not(extractTree(e))
    case ExUMinus(e) => injectCast(xt.UMinus.apply)(e)
    case ExBVNot(e)  => injectCast(xt.BVNot.apply)(e)

    case ExNotEquals(l, r) => xt.Not(extractEquals(tr, l, r).setPos(tr.sourcePos))

    case ExEquals(l, r) => extractEquals(tr, l, r)

    case If(t1,t2,t3) =>
      xt.IfExpr(extractTree(t1), extractTree(t2), extractTree(t3))

    case TypeApply(s @ Select(t, _), Seq(tpt)) if s.symbol == defn.Any_asInstanceOf || s.symbol == defn.Any_typeCast =>
      xt.AsInstanceOf(extractTree(t), extractType(tpt))

    case TypeApply(s @ Select(t, _), Seq(tpt)) if s.symbol == defn.Any_isInstanceOf =>
      // Unlike type patterns, `isInstanceOf[p.C]` does not test the outer instance
      val tpe = extractType(tpt) match {
        case pt: xt.PathType => pt.tpe
        case tpe => tpe
      }
      xt.IsInstanceOf(extractTree(t), tpe)

    case Match(scrut, cases) =>
      xt.MatchExpr(extractTree(scrut), cases.map(cd => extractMatchCase(cd, extractType(scrut))))

    case t @ This(_) =>
      extractType(t) match {
        case ct: xt.ClassType => extractThis(t.tpe.asInstanceOf[ThisType].cls, ct)(using t.sourcePos)
        case lct: xt.LocalClassType => xt.LocalThis(lct)
        case _ => outOfSubsetError(t, "Invalid usage of `this`")
      }

    case s @ Super(_, _) =>
      extractType(s) match {
        case ct: xt.ClassType => xt.Super(ct)
        case lct: xt.LocalClassType => xt.Super(lct.toClassType)
        case _ => outOfSubsetError(s, s"Invalid usage of `super`")
      }

    case ExArrayFill(baseType, length, defaultValue) =>
      val lengthRec = extractTree(length)
      val defaultValueRec = extractTree(defaultValue)
      xt.LargeArray(OrderedMap.empty, extractTree(defaultValue), extractTree(length), extractType(baseType))

    case ExArrayUpdate(array, index, newValue) =>
      xt.ArrayUpdate(extractTree(array), extractTree(index), extractTree(newValue))

    case ExArrayUpdated(array, index, newValue) =>
      xt.ArrayUpdated(extractTree(array), extractTree(index), extractTree(newValue))

    case ExArrayLength(array) =>
      xt.ArrayLength(extractTree(array))

    case ExArrayApply(array, index) => xt.ArraySelect(extractTree(array), extractTree(index))

    case ExListLiteral(tpt, args) => invariantListLiteral(tpt, args, tr.sourcePos)

    case ExCovListLiteral(tpt, args) => covariantListLiteral(tpt, args, tr.sourcePos)

    case ExImplies(lhs, rhs) =>
      xt.Implies(extractTree(lhs), extractTree(rhs))

    case ExSplitAnd(lhs, rhs) =>
      xt.SplitAnd(extractTree(lhs), extractTree(rhs))

    case ExGhost(body) =>
      xt.Annotated(extractTree(body), Seq(xt.Ghost))

    case at @ ExAndThen(lhs, rhs) =>
      val elhs = extractTree(lhs)
      val erhs = extractTree(rhs)
      extractType(at) match {
        case xt.FunctionType(Seq(from), to) =>
          val x = xt.ValDef.fresh("x", from)
          xt.Lambda(Seq(x), xt.Application(erhs, Seq(xt.Application(elhs, Seq(x.toVariable)))))
        case other => outOfSubsetError(at, s"Unexpected type $other for andThen combinator")
      }

    case at @ ExCompose(lhs, rhs) =>
      val elhs = extractTree(lhs)
      val erhs = extractTree(rhs)
      extractType(at) match {
        case xt.FunctionType(Seq(from), to) =>
          val x = xt.ValDef.fresh("x", from)
          xt.Lambda(Seq(x), xt.Application(elhs, Seq(xt.Application(erhs, Seq(x.toVariable)))))
        case other => outOfSubsetError(at, s"Unexpected type $other for compose combinator")
      }

    case app @ Apply(tree, args) if defn.isFunctionType(tree.tpe) =>
      xt.Application(extractTree(tree), args map extractTree).setPos(app.sourcePos)

    case NamedArg(name, arg) => extractTree(arg)

    case ex @ ExIdentifier(sym, tpt) if dctx.vars contains sym => dctx.vars(sym)().setPos(ex.sourcePos)
    case ex @ ExIdentifier(sym, tpt) if dctx.mutableVars contains sym => dctx.mutableVars(sym)().setPos(ex.sourcePos)

    case ExSqrtCall(rhs) => xt.Sqrt(xt.RoundNearestTiesToEven.setPos(tr.sourcePos), extractTree(rhs)).setPos(tr.sourcePos)
    case ExFloorCall(rhs) => xt.FPRound(xt.RoundTowardNegative.setPos(tr.sourcePos), extractTree(rhs)).setPos(tr.sourcePos)
    case ExCeilCall(rhs) => xt.FPRound(xt.RoundTowardPositive.setPos(tr.sourcePos), extractTree(rhs)).setPos(tr.sourcePos)
    case ExRintCall(rhs) => xt.FPRound(xt.RoundNearestTiesToEven.setPos(tr.sourcePos), extractTree(rhs)).setPos(tr.sourcePos)
    case ExFPAbsCall(rhs) => xt.FPAbs(extractTree(rhs)).setPos(tr.sourcePos)
    case ExFPMaxCall(lhs, rhs) => extractFPMinMax(lhs, rhs, tr.sourcePos, max = true)
    case ExFPMinCall(lhs, rhs) => extractFPMinMax(lhs, rhs, tr.sourcePos, max = false)

    case ExDoubleToLongBits(arg) =>
      val pos = tr.sourcePos
      val fp = xt.ValDef.fresh("fp", extractType(arg)).setPos(pos)
      val bv = xt.ValDef.fresh("toBinary", xt.BVType(true, 64)).setPos(pos)
      val isNaN = xt.FPIsNaN(fp.toVariable).setPos(pos)
      val canonicalNaN = xt.Int64Literal(0x7ff8000000000000L).setPos(pos)
      // TODO: do something about the explicit choose error message
      val toBinary = xt.Annotated(
        xt.Choose(bv, xt.Equals(xt.FPFromBinary(11, 53, bv.toVariable).setPos(pos), fp.toVariable)).setPos(pos),
        Seq(xt.DropVCs)
      ).setPos(pos)
      val body = xt.IfExpr(isNaN, canonicalNaN, toBinary).setPos(pos)
      xt.Let(fp, extractTree(arg), body).setPos(pos)

    case ExDoubleToRawLongBits(arg) =>
      val pos = tr.sourcePos
      val fp = xt.ValDef.fresh("fp", extractType(arg)).setPos(pos)
      val bv = xt.ValDef.fresh("toBinary", xt.BVType(true, 64)).setPos(pos)
      val isNaN = xt.FPIsNaN(fp.toVariable).setPos(pos)
      val canonicalNaN = xt.Int64Literal(0x7ff8000000000000L).setPos(pos)
      // TODO: do something about the explicit choose error message
      val toBinary = xt.Annotated(
        xt.Choose(bv, xt.Equals(xt.FPFromBinary(11, 53, bv.toVariable).setPos(pos), fp.toVariable)).setPos(pos),
        Seq(xt.DropVCs)
      ).setPos(pos)
      xt.Let(fp, extractTree(arg), toBinary).setPos(pos)

    case ExLongBitsToDouble(arg) =>
      xt.FPFromBinary(11, 53, extractTree(arg)).setPos(tr.sourcePos)

    case ExFloatToIntBits(arg) =>
      val pos = tr.sourcePos
      val fp = xt.ValDef.fresh("fp", extractType(arg)).setPos(pos)
      val bv = xt.ValDef.fresh("toBinary", xt.BVType(true, 32)).setPos(pos)
      val isNaN = xt.FPIsNaN(fp.toVariable).setPos(pos)
      val canonicalNaN = xt.Int32Literal(0x7fc00000).setPos(pos)
      // TODO: do something about the explicit choose error message
      val toBinary = xt.Annotated(
        xt.Choose(bv, xt.Equals(xt.FPFromBinary(8, 24, bv.toVariable).setPos(pos), fp.toVariable)).setPos(pos),
        Seq(xt.DropVCs)
      ).setPos(pos)
      val body = xt.IfExpr(isNaN, canonicalNaN, toBinary).setPos(pos)
      xt.Let(fp, extractTree(arg), body).setPos(pos)

    case ExFloatToRawIntBits(arg) =>
      val pos = tr.sourcePos
      val fp = xt.ValDef.fresh("fp", extractType(arg)).setPos(pos)
      val bv = xt.ValDef.fresh("toBinary", xt.BVType(true, 32)).setPos(pos)
      val isNaN = xt.FPIsNaN(fp.toVariable).setPos(pos)
      val canonicalNaN = xt.Int32Literal(0x7fc00000).setPos(pos)
      val toBinary = xt.Annotated(
        xt.Choose(bv, xt.Equals(xt.FPFromBinary(8, 24, bv.toVariable).setPos(pos), fp.toVariable)).setPos(pos),
        Seq(xt.DropVCs)
      ).setPos(pos)
      xt.Let(fp, extractTree(arg), toBinary).setPos(pos)

    case ExIntBitsToFloat(arg) =>
      xt.FPFromBinary(8, 24, extractTree(arg)).setPos(tr.sourcePos)

    case ExThisCall(tt, sym, tps, args) =>
      extractCall(tr, Some(tpd.This(tt.cls)), sym, tps, args)

    case ExCastCall(expr, from, to) =>
      (extractType(from)(using dctx, NoSourcePosition), extractType(to)(using dctx, NoSourcePosition)) match {
        case (xt.BVType(true, size), newType @ xt.BVType(true, newSize)) =>
          if (size > newSize) xt.BVNarrowingCast(extractTree(expr), newType)
          else                xt.BVWideningCast(extractTree(expr), newType)
        case (xt.BVType(true, _), xt.FPType(e, s)) =>
          xt.FPCast(e, s, xt.RoundNearestTiesToEven, extractTree(expr))
        case (xt.FPType(_, _), xt.FPType(e, s)) =>
          xt.FPCast(e, s, xt.RoundNearestTiesToEven, extractTree(expr))
        case (fromType, toType) =>
          outOfSubsetError(tr, s"Stainless does not support casts from $fromType to $toType")
      }

    case c@ExCall(rec, sym, tps, args) =>
      extractCall(c, rec, sym, tps, args)

    // default behaviour is to complain :)
    case _ => outOfSubsetError(tr, s"Stainless does not support expression: `$tr`")
  }).ensurePos(tr.sourcePos)

  private def invariantListLiteral(tpt: tpd.Tree, args: List[tpd.Tree], pos: inox.utils.Position)(using dctx: DefContext): xt.Expr =
    listLiteral(tp => xt.ClassType(getIdentifier(consSymbol), Seq(tp)), tp => xt.ClassType(getIdentifier(nilSymbol), Seq(tp)))(tpt, args, pos)

  private def covariantListLiteral(tpt: tpd.Tree, args: List[tpd.Tree], pos: inox.utils.Position)(using dctx: DefContext): xt.Expr =
    listLiteral(tp => xt.ClassType(getIdentifier(covConsSymbol), Seq(tp)), _ => xt.ClassType(getIdentifier(covNilSymbol), Seq.empty))(tpt, args, pos)

  private def listLiteral(mkCons: xt.Type => xt.ClassType, mkNil: xt.Type => xt.ClassType)
                         (tpt: tpd.Tree, args: List[tpd.Tree], pos: inox.utils.Position)(using dctx: DefContext): xt.Expr = {
    val tpe = extractType(tpt)
    val cons = mkCons(tpe)
    val nil = mkNil(tpe)
    extractSeq(args).foldRight(xt.ClassConstructor(nil, Seq.empty).setPos(pos)) {
      case (e, ls) => xt.ClassConstructor(cons, Seq(e, ls)).setPos(e)
    }
  }

  private def classSelector(ct: xt.ClassType | xt.LocalClassType, lhs: xt.Expr, fieldId: SymbolIdentifier)(using dctx: DefContext): xt.Expr = ct match {
    case _: xt.ClassType =>
      xt.ClassSelector(lhs, fieldId)
    case lct: xt.LocalClassType =>
      // The field may be inherited from a concrete local parent (see `extractParentArguments`)
      def findField(id: Identifier): Option[xt.ValDef] = dctx.localClasses.get(id).flatMap { lcd =>
        lcd.fields.collectFirst { case vd @ xt.ValDef(`fieldId`, _, _) => vd }.orElse(
          lcd.parents.collect { case p: xt.ClassType => p.id case p: xt.LocalClassType => p.id }.flatMap(findField).headOption)
      }
      xt.LocalClassSelector(lhs, fieldId, findField(lct.id).map(_.tpe).getOrElse(xt.Untyped))
  }

  private def methodInvocation(ct: xt.ClassType | xt.LocalClassType, lhs: xt.Expr, fnId: SymbolIdentifier, tps: Seq[xt.Type], args: Seq[xt.Expr])(using dctx: DefContext): xt.Expr = ct match {
    case _: xt.ClassType =>
      xt.MethodInvocation(lhs, fnId, tps, args)
    case lct: xt.LocalClassType =>
      // The method may be inherited from a local parent
      def findMethod(id: Identifier): Option[xt.LocalMethodDef] = dctx.localClasses.get(id).flatMap { lcd =>
        lcd.methods.find(_.id == fnId).orElse(
          lcd.parents.collect { case p: xt.ClassType => p.id case p: xt.LocalClassType => p.id }.flatMap(findMethod).headOption)
      }
      val fd = findMethod(lct.id).getOrElse(outOfSubsetError(lhs.getPos, s"Stainless does not support this call to ${fnId.name}"))
      xt.LocalMethodInvocation(
        lhs,
        xt.ValDef(fnId, xt.FunctionType(fd.params.map(_.tpe), fd.returnType)).toVariable,
        fd.tparams.map(_.tp),
        tps,
        args
      )
  }

  /** The property of the law `name` of the quotient `qual.this` (see `stainless.lang.Quotient`). */
  private def quotientLaw(tr: tpd.Tree, qual: tpd.Tree, name: String, args: Seq[tpd.Tree])(using dctx: DefContext): xt.Expr = {
    given pos: SourcePosition = tr.sourcePos
    val eqv = qual.tpe.widen.classSymbol.info.member(termName("eqv")).symbol
    if (!eqv.exists) outOfSubsetError(tr, s"Cannot find the method `eqv` of the quotient")
    val ths = extractTree(qual)
    val vds = args.map(a => xt.ValDef.fresh("x", extractType(a)).setPos(pos))
    val vs = vds.map(_.toVariable)
    def eqvCall(a: xt.Expr, b: xt.Expr): xt.Expr = xt.MethodInvocation(a, getIdentifier(eqv), Seq(), Seq(b)).setPos(pos)
    val prop = (name, vs) match {
      case ("eqvReflexive", Seq()) => eqvCall(ths, ths)
      case ("eqvSymmetric", Seq(that)) => xt.Equals(eqvCall(ths, that), eqvCall(that, ths)).setPos(pos)
      case ("eqvTransitive", Seq(b, c)) =>
        xt.Or(xt.Not(xt.And(eqvCall(ths, b), eqvCall(b, c)).setPos(pos)).setPos(pos), eqvCall(ths, c)).setPos(pos)
      case _ => outOfSubsetError(tr, s"Unexpected call to the law $name of the quotient")
    }
    (vds zip args).foldRight(prop) { case ((vd, a), body) => xt.Let(vd, extractTree(a), body).setPos(pos) }
  }

  private def extractCall(tr: tpd.Tree, rec: Option[tpd.Tree], sym: Symbol, tps: Seq[tpd.Tree], args: Seq[tpd.Tree])(using dctx: DefContext): xt.Expr = {
    if (isSyntheticArrayAccessor(sym))
      outOfSubsetError(tr, s"Stainless does not support references to the synthetic accessor `${sym.name.toString}`")
    rec match {
    // The default of a law of `stainless.lang.Quotient`, which Stainless ignores: its property
    case Some(sup @ Super(qual, _)) if sym.owner.fullName.toString == "stainless.lang.Quotient" &&
        Seq("eqvReflexive", "eqvSymmetric", "eqvTransitive").contains(sym.name.toString) =>
      quotientLaw(tr, qual, sym.name.toString, args)

    // A super call within a trait, which the compiler calls through a super accessor of the trait
    case None | Some(This(_)) if sym.name.is(NameKinds.SuperAccessorName) =>
      val trt = sym.owner
      val target =
        try transform.ResolveSuper.rebindSuper(trt, sym)
        catch { case _: AssertionError => NoSymbol }
      if (!target.exists)
        outOfSubsetError(tr, s"Stainless cannot resolve the super call through ${sym.name.show} in ${trt.name.show}")
      val ct = extractType(trt.thisType.baseType(target.owner))(using dctx, tr.sourcePos) match {
        case ct: xt.ClassType => ct
        case _ => outOfSubsetError(tr, s"Invalid usage of `super`")
      }
      xt.MethodInvocation(
        xt.Super(ct).setPos(tr.sourcePos),
        getIdentifier(target),
        tps map extractType,
        extractArgs(target, args)
      ).setPos(tr.sourcePos)

    // A super call within a class with several parents, where `super` has the intersection type of the
    // parents: we give `super` the type of the class declaring the method called
    case Some(sup @ Super(_, _)) if (sup.tpe match {
      case SuperType(_, supTpe: AndType) =>
        def components(tp: Type): Seq[Type] = tp match {
          case AndType(l, r) => components(l) ++ components(r)
          case _ => Seq(tp)
        }
        components(supTpe).count(isValidParentType(_)) > 1 &&
          !sym.isField && !(sym `isOneOf` (ParamAccessor | CaseAccessor))
      case _ => false
    }) =>
      val SuperType(thisTpe, _) = sup.tpe: @unchecked
      val ct = extractType(thisTpe.baseType(sym.owner))(using dctx, tr.sourcePos) match {
        case ct: xt.ClassType => ct
        case _ => outOfSubsetError(tr, s"Stainless does not support super calls in local classes with several parents")
      }
      xt.MethodInvocation(
        xt.Super(ct).setPos(sup.sourcePos),
        getIdentifier(sym),
        tps map extractType,
        extractArgs(sym, args)
      ).setPos(tr.sourcePos)

    case None if (sym.owner `is` ModuleClass) && ((sym.owner `is` Case) || isMemberObject(sym.owner)) =>
      val ct = extractType(sym.owner.thisType)(using dctx, tr.sourcePos).asInstanceOf[xt.ClassType]
      xt.MethodInvocation(
        xt.This(ct).setPos(tr.sourcePos),
        getIdentifier(sym),
        tps map extractType,
        extractArgs(sym, args)
      ).setPos(tr.sourcePos)

    case None =>
      dctx.localFuns.get(sym) match {
        case None =>
          xt.FunctionInvocation (getIdentifier (sym), tps map extractType, extractArgs (sym, args) ).setPos(tr.sourcePos)
        case Some((id, tparams, tpe)) =>
          xt.ApplyLetRec(id, tparams.map(_.tp), tpe, tps map extractType, extractArgs(sym, args)).setPos(tr.sourcePos)
      }

    case Some(lhs) => stripAnnotationsExceptStrictBV(extractType(lhs)(using dctx.setResolveTypes(true))).stripToplevelRefinement match {
      case ct: (xt.ClassType | xt.LocalClassType) =>
        val isCtorField = (sym `is` ParamAccessor) || (sym `is` CaseAccessor)
        val isNonCtorField = sym.isField && !isCtorField
        val exLhs = extractTree(lhs)
        if (isCtorField) {
          // For constructor field, we issue a field selection.
          assert(args.isEmpty)
          assert(tps.isEmpty)
          classSelector(ct, exLhs, getIdentifier(sym))
        } else if (isNonCtorField) {
          // For non-constructor field, we issue a method call to the associated accessor function
          assert(args.isEmpty)
          assert(tps.isEmpty)
          // Important: here, we use getFieldAccessorIdentifier to get the stainless.SymbolIdentifier of the accessor function.
          // The stainless.SymbolIdentifier returned by getIdentifier(sym) is used to identify the @field-annotated function.
          methodInvocation(ct, exLhs, getFieldAccessorIdentifier(sym), Seq.empty, Seq.empty)
        } else {
          methodInvocation(
            ct,
            exLhs,
            getIdentifier(sym),
            tps.map(extractType),
            extractArgs(sym, args)
          )
        }

      case ft: xt.FunctionType =>
        xt.Application(extractTree(lhs), args.map(extractTree)).setPos(ft)

      case pi: xt.PiType =>
        xt.Application(extractTree(lhs), args.map(extractTree)).setPos(pi)

      case tpe => (tpe, sym.name.decode.toString, args) match {
        case (xt.StringType(), "+", Seq(rhs)) => xt.StringConcat(extractTree(lhs), extractTree(rhs))
        case (xt.IntegerType() | xt.BVType(_,_) | xt.RealType() | xt.FPType(_,_), "+", Seq(rhs)) =>
          injectCasts(xt.Plus.apply)(lhs, rhs)

        case (xt.SetType(_), "+",  Seq(rhs)) => xt.SetAdd(extractTree(lhs), extractTree(rhs))
        case (xt.SetType(_), "++", Seq(rhs)) => xt.SetUnion(extractTree(lhs), extractTree(rhs))
        case (xt.SetType(_), "&",  Seq(rhs)) => xt.SetIntersection(extractTree(lhs), extractTree(rhs))
        case (xt.SetType(_), "--", Seq(rhs)) => xt.SetDifference(extractTree(lhs), extractTree(rhs))
        case (xt.SetType(_), "subsetOf", Seq(rhs)) => xt.SubsetOf(extractTree(lhs), extractTree(rhs))
        case (xt.SetType(_), "contains", Seq(rhs)) => xt.ElementOfSet(extractTree(rhs), extractTree(lhs))
        case (xt.SetType(b), "isEmpty", Seq()) => xt.Equals(extractTree(lhs), xt.FiniteSet(Seq(), b))
        case (xt.SetType(b), "-", Seq(rhs)) => xt.SetDifference(extractTree(lhs), xt.FiniteSet(Seq(extractTree(rhs)), b).setPos(tr.sourcePos))

        case (xt.BagType(_), "+",   Seq(rhs)) => xt.BagAdd(extractTree(lhs), extractTree(rhs))
        case (xt.BagType(_), "++",  Seq(rhs)) => xt.BagUnion(extractTree(lhs), extractTree(rhs))
        case (xt.BagType(_), "&",   Seq(rhs)) => xt.BagIntersection(extractTree(lhs), extractTree(rhs))
        case (xt.BagType(_), "--",  Seq(rhs)) => xt.BagDifference(extractTree(lhs), extractTree(rhs))
        case (xt.BagType(_), "get", Seq(rhs)) => xt.MultiplicityInBag(extractTree(rhs), extractTree(lhs))

        case (xt.ArrayType(_), "apply",   Seq(rhs))          => xt.ArraySelect(extractTree(lhs), extractTree(rhs))
        case (xt.ArrayType(_), "length",  Seq())             => xt.ArrayLength(extractTree(lhs))
        case (xt.ArrayType(_), "updated", Seq(index, value)) => xt.ArrayUpdated(extractTree(lhs), extractTree(index), extractTree(value))
        case (xt.ArrayType(_), "update",  Seq(index, value)) => xt.ArrayUpdate(extractTree(lhs), extractTree(index), extractTree(value))
        case (xt.ArrayType(_), "clone",   Seq())             => extractTree(lhs)

        case (xt.MutableMapType(_, _), "apply", Seq(rhs)) =>
          xt.MutableMapApply(extractTree(lhs), extractTree(rhs))

        case (xt.MutableMapType(_, _), "update", Seq(key, value)) =>
          xt.MutableMapUpdate(extractTree(lhs), extractTree(key), extractTree(value))

        case (xt.MutableMapType(_, _), "updated", Seq(key, value)) =>
          xt.MutableMapUpdated(extractTree(lhs), extractTree(key), extractTree(value))

        case (xt.MutableMapType(_, _), "duplicate", Seq()) =>
          xt.MutableMapDuplicate(extractTree(lhs))

        case (xt.MapType(_, _), "get", Seq(rhs)) =>
          xt.MapApply(extractTree(lhs), extractTree(rhs))

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "apply", Seq(rhs)) =>
          val (l, r) = (extractTree(lhs), extractTree(rhs))
          val someTpe = xt.ClassType(getIdentifier(someSymbol), Seq(to)).setPos(tr.sourcePos)
          xt.Assert(
            xt.IsInstanceOf(xt.MapApply(l, r).setPos(tr.sourcePos), someTpe).setPos(tr.sourcePos),
            Some("Map undefined at this index"),
            xt.ClassSelector(
              xt.AsInstanceOf(xt.MapApply(l, r).setPos(tr.sourcePos), someTpe).setPos(tr.sourcePos),
              getIdentifier(someSymbol.info.decl(termName("v")).symbol)
            ).setPos(tr.sourcePos)
          )

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "isDefinedAt" | "contains", Seq(rhs)) =>
          xt.Not(xt.Equals(
            xt.MapApply(extractTree(lhs), extractTree(rhs)).setPos(tr.sourcePos),
            xt.ClassConstructor(
              xt.ClassType(getIdentifier(noneSymbol), Seq(to)).setPos(tr.sourcePos),
              Seq.empty
            ).setPos(tr.sourcePos)
          ).setPos(tr.sourcePos))

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "updated" | "+", Seq(key, value)) =>
          xt.MapUpdated(
            extractTree(lhs), extractTree(key),
            xt.ClassConstructor(
              xt.ClassType(getIdentifier(someSymbol), Seq(to)).setPos(tr.sourcePos),
              Seq(extractTree(value))
            ).setPos(tr.sourcePos)
          )

        case (xt.MapType(from, xt.ClassType(_, Seq(to))), "+", Seq(rhs)) =>
          val vd = xt.ValDef(FreshIdentifier("x", true), xt.TupleType(Seq(from, to)).setPos(tr.sourcePos)).setPos(tr.sourcePos)
          xt.Let(vd, extractTree(rhs), xt.MapUpdated(
            extractTree(lhs), xt.TupleSelect(vd.toVariable, 1).setPos(tr.sourcePos),
            xt.ClassConstructor(
              xt.ClassType(getIdentifier(someSymbol), Seq(to)).setPos(tr.sourcePos),
              Seq(xt.TupleSelect(vd.toVariable, 2).setPos(tr.sourcePos))
            ).setPos(tr.sourcePos)
          ).setPos(tr.sourcePos))

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "removed" | "-", Seq(key)) =>
          xt.MapUpdated(
            extractTree(lhs), extractTree(key),
            xt.ClassConstructor(
              xt.ClassType(getIdentifier(noneSymbol), Seq(to)).setPos(tr.sourcePos),
              Seq.empty
            ).setPos(tr.sourcePos)
          )

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "++", Seq(rhs)) =>
          extractTree(rhs) match {
            case xt.FiniteMap(pairs, default, keyType, valueType) =>
              pairs.foldLeft(extractTree(lhs)) { case (map, (k, v)) =>
                xt.MapUpdated(map, k, v).setPos(tr.sourcePos)
              }

            case _ => outOfSubsetError(tr, "Can't extract map union with non-finite map")
          }

        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "--", Seq(rhs)) =>
          extractTree(rhs) match {
            case xt.FiniteSet(els, _) =>
              val none = xt.ClassConstructor(
                xt.ClassType(getIdentifier(noneSymbol), Seq(to)).setPos(tr.sourcePos),
                Seq.empty
              ).setPos(tr.sourcePos)

              els.foldLeft(extractTree(lhs)) { case (map, k) =>
                xt.MapUpdated(map, k, none).setPos(tr.sourcePos)
              }

            case _ => outOfSubsetError(tr, "Can't extract map diff with non-finite map")
          }


        case (xt.MapType(_, xt.ClassType(_, Seq(to))), "getOrElse", Seq(key, orElse)) =>
          xt.MethodInvocation(
            xt.MapApply(extractTree(lhs), extractTree(key)).setPos(tr.sourcePos),
            getIdentifier(optionSymbol.info.decl(termName("getOrElse")).symbol),
            Seq.empty,
            Seq(xt.Lambda(Seq(), extractTree(orElse)).setPos(tr.sourcePos))
          )

        case (StrictBVType(_, _), "unary_~",  Seq())    => xt.BVNot(extractTree(lhs))
        case (StrictBVType(_, _), "unary_-",  Seq())    => xt.UMinus(extractTree(lhs))
        case (StrictBVType(_, _), "+",        Seq(rhs)) => xt.Plus(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "-",        Seq(rhs)) => xt.Minus(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "*",        Seq(rhs)) => xt.Times(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "%",        Seq(rhs)) => xt.Remainder(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "/",        Seq(rhs)) => xt.Division(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), ">",        Seq(rhs)) => xt.GreaterThan(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), ">=",       Seq(rhs)) => xt.GreaterEquals(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "<",        Seq(rhs)) => xt.LessThan(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "<=",       Seq(rhs)) => xt.LessEquals(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "|",        Seq(rhs)) => xt.BVOr(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "&",        Seq(rhs)) => xt.BVAnd(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "^",        Seq(rhs)) => xt.BVXor(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), "<<",       Seq(rhs)) => xt.BVShiftLeft(extractTree(lhs), extractTree(rhs))
        case (StrictBVType(_, _), ">>>",      Seq(rhs)) => xt.BVLShiftRight(extractTree(lhs), extractTree(rhs))

        // Conversions to unsigned types: zero-extension or truncation of an unsigned value, and
        // sign-extension or truncation of a signed value followed by a reinterpretation of its bits
        case (StrictBVType(false, size), UnsignedConversion(size2), Seq()) =>
          if (size < size2) xt.BVWideningCast(extractTree(lhs), xt.BVType(false, size2))
          else if (size > size2) xt.BVNarrowingCast(extractTree(lhs), xt.BVType(false, size2))
          else extractTree(lhs)
        // Conversions of signed values and of `BigInt`s (modulo 2^size); a literal in the range of the unsigned
        // type is extracted as a literal of that type (unsigned literals are written as `200.toUByte`)
        case (xt.BVType(true, _) | xt.IntegerType(), UnsignedConversion(size), Seq()) =>
          val e = extractTree(lhs)
          val literal = e match {
            case lit @ xt.BVLiteral(true, _, _) => Some(lit.toBigInt)
            case xt.IntegerLiteral(n) => Some(n)
            case _ => None
          }
          (literal, tpe) match {
            case (Some(n), _) if 0 <= n && n < BigInt(2).pow(size) => xt.BVLiteral(false, n, size)
            case (_, xt.BVType(true, size1)) => toUnsigned(e, size1, size)
            case _ => xt.IntToBV(size, false, e)
          }

        case (StrictBVType(false, _), "toBigInt", Seq()) =>
          xt.BVToInt(extractTree(lhs))

        // An uninterpreted (`@extern`) function of `stainless.math.UnsignedStrings`
        case (StrictBVType(false, size), "toStringUnsigned", Seq()) =>
          xt.FunctionInvocation(getIdentifier(unsignedToStringSyms(size)), Seq.empty, Seq(extractTree(lhs)))

        case (StrictBVType(signed, size), "toByte",  Seq()) =>
          toSigned(extractTree(lhs), signed, size, 8)
        case (StrictBVType(signed, size), "toShort",  Seq()) =>
          toSigned(extractTree(lhs), signed, size, 16)
        case (StrictBVType(signed, size), "toInt",  Seq()) =>
          toSigned(extractTree(lhs), signed, size, 32)
        case (StrictBVType(signed, size), "toLong",  Seq()) =>
          toSigned(extractTree(lhs), signed, size, 64)

        // `BigInt.toInt` / `BigInt.toLong`: integer to bitvector conversion, modulo 2^size
        case (xt.IntegerType(), "toInt",  Seq()) =>
          xt.IntToBV(32, true, extractTree(lhs))
        case (xt.IntegerType(), "toLong",  Seq()) =>
          xt.IntToBV(64, true, extractTree(lhs))

        case (_, "unary_+", Seq()) => injectCast(e => e)(lhs)
        case (_, "-",   Seq(rhs)) => injectCasts(xt.Minus.apply)(lhs, rhs)
        case (_, "*",   Seq(rhs)) => injectCasts(xt.Times.apply)(lhs, rhs)
        case (_, "%",   Seq(rhs)) => injectCasts(xt.Remainder.apply)(lhs, rhs)
        case (_, "mod", Seq(rhs)) => xt.Modulo(extractTree(lhs), extractTree(rhs))
        case (_, "/",   Seq(rhs)) => injectCasts(xt.Division.apply)(lhs, rhs)
        case (_, ">",   Seq(rhs)) => injectCasts(xt.GreaterThan.apply)(lhs, rhs)
        case (_, ">=",  Seq(rhs)) => injectCasts(xt.GreaterEquals.apply)(lhs, rhs)
        case (_, "<",   Seq(rhs)) => injectCasts(xt.LessThan.apply)(lhs, rhs)
        case (_, "<=",  Seq(rhs)) => injectCasts(xt.LessEquals.apply)(lhs, rhs)

        case (xt.BVType(_, _), "|",   Seq(rhs)) => injectCasts(xt.BVOr.apply)(lhs, rhs)
        case (xt.BVType(_, _), "&",   Seq(rhs)) => injectCasts(xt.BVAnd.apply)(lhs, rhs)
        case (xt.BVType(_, _), "^",   Seq(rhs)) => injectCasts(xt.BVXor.apply)(lhs, rhs)
        // `Int` and `Long` shifts take their amount modulo the width, unlike the bit-vector shifts of inox
        case (xt.BVType(_, _), "<<",  Seq(rhs)) => injectCastsForShift(xt.JVMShiftLeft.apply)(lhs, rhs)
        case (xt.BVType(_, _), ">>",  Seq(rhs)) => injectCastsForShift(xt.JVMAShiftRight.apply)(lhs, rhs)
        case (xt.BVType(_, _), ">>>", Seq(rhs)) => injectCastsForShift(xt.JVMLShiftRight.apply)(lhs, rhs)

        case (xt.BooleanType(), "|", Seq(rhs)) => xt.BoolBitwiseOr(extractTree(lhs), extractTree(rhs))
        case (xt.BooleanType(), "&", Seq(rhs)) => xt.BoolBitwiseAnd(extractTree(lhs), extractTree(rhs))
        case (xt.BooleanType(), "^", Seq(rhs)) => xt.BoolBitwiseXor(extractTree(lhs), extractTree(rhs))

        case (_, "&&",  Seq(rhs)) => xt.And(extractTree(lhs), extractTree(rhs))
        case (_, "||",  Seq(rhs)) => xt.Or(extractTree(lhs), extractTree(rhs))

        case (tpe @ xt.FPType(_,_), "isPositive", Seq()) => xt.FPIsPositive(extractTree(lhs)).setPos(tr.sourcePos)
        case (tpe @ xt.FPType(_,_), "isNegative", Seq()) => xt.FPIsNegative(extractTree(lhs)).setPos(tr.sourcePos)
        case (tpe @ xt.FPType(_,_), "isZero", Seq()) => xt.FPIsZero(extractTree(lhs)).setPos(tr.sourcePos)
        case (tpe @ xt.FPType(_,_), "isFinite", Seq()) =>
          val pos = tr.sourcePos
          val vd = xt.ValDef.fresh("fp", tpe).setPos(pos)
          val notInf = xt.Not(xt.FPIsInfinite(vd.toVariable).setPos(pos)).setPos(pos)
          val notNaN = xt.Not(xt.FPIsNaN(vd.toVariable).setPos(pos)).setPos(pos)
          val body = xt.And(notInf, notNaN).setPos(pos)
          xt.Let(vd, extractTree(lhs), body)
        case (xt.FPType(_,_), "isInfinity" | "isInfinite", Seq()) =>
          xt.FPIsInfinite(extractTree(lhs)).setPos(tr.sourcePos)
        case (xt.FPType(_,_), "isNaN", Seq()) => xt.FPIsNaN(extractTree(lhs)).setPos(tr.sourcePos)
        case (xt.FPType(_,_), "isPosInfinity", Seq()) =>
          val pos = tr.sourcePos
          val vd = xt.ValDef.fresh("fp", tpe).setPos(pos)
          val isPos = xt.FPIsPositive(vd.toVariable).setPos(pos)
          val isInf = xt.FPIsInfinite(vd.toVariable).setPos(pos)
          val body = xt.And(isPos, isInf).setPos(pos)
          xt.Let(vd, extractTree(lhs), body)
        case (xt.FPType(_,_), "isNegInfinity", Seq()) =>
          val pos = tr.sourcePos
          val vd = xt.ValDef.fresh("fp", tpe).setPos(pos)
          val isNeg = xt.FPIsNegative(vd.toVariable).setPos(pos)
          val isInf = xt.FPIsInfinite(vd.toVariable).setPos(pos)
          val body = xt.And(isNeg, isInf).setPos(pos)
          xt.Let(vd, extractTree(lhs), body)
        case (xt.FPType(_,_), "equiv", Seq(rhs)) =>
          if tpe == extractType(rhs) then xt.Equals(extractTree(lhs), extractTree(rhs))
          else outOfSubsetError(lhs, "The .equiv() method can only compare floats of the same type.")
        case (xt.FPType(e,s), "toDegrees", Seq()) =>
          val arg = xt.FPCast(11, 53, xt.RoundNearestTiesToEven, extractTree(lhs))
          val res = xt.FPDiv(
            xt.RoundNearestTiesToEven,
            xt.FPMul(xt.RoundNearestTiesToEven, arg, xt.Float64Literal(180)),
            xt.Float64Literal(scala.math.Pi)
          )
          xt.FPCast(e, s, xt.RoundNearestTiesToEven, res).setPos(tr.sourcePos)
        case (xt.FPType(e,s), "toRadians", Seq()) =>
          val arg = xt.FPCast(11, 53, xt.RoundNearestTiesToEven, extractTree(lhs))
          val res = xt.FPMul(
            xt.RoundNearestTiesToEven,
            xt.FPDiv(xt.RoundNearestTiesToEven, arg, xt.Float64Literal(180)),
            xt.Float64Literal(scala.math.Pi)
          )
          xt.FPCast(e, s, xt.RoundNearestTiesToEven, res).setPos(tr.sourcePos)


        case (tpe, "toByte", Seq()) => tpe match {
          case xt.BVType(true, 8) => extractTree(lhs)
          case xt.BVType(true, 16 | 32 | 64) => xt.BVNarrowingCast(extractTree(lhs), xt.BVType(true, 8))
          case xt.FPType(8, 24) => xt.FPToBV(8, true, xt.RoundTowardZero, extractTree(lhs))
          case xt.FPType(11, 53) => xt.FPToBV(8, true, xt.RoundTowardZero, extractTree(lhs))
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toByte from $tpe")
        }

        case (tpe, "toShort", Seq()) => tpe match {
          case xt.BVType(true, 8) => xt.BVWideningCast(extractTree(lhs), xt.BVType(true, 16))
          case xt.BVType(true, 16) => extractTree(lhs)
          case xt.BVType(true, 32 | 64) => xt.BVNarrowingCast(extractTree(lhs), xt.BVType(true, 16))
          case xt.FPType(8, 24) => xt.FPToBV(16, true, xt.RoundTowardZero, extractTree(lhs))
          case xt.FPType(11, 53) => xt.FPToBV(16, true, xt.RoundTowardZero, extractTree(lhs))
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toShort from $tpe")
        }

        case (tpe, "toInt", Seq()) => tpe match {
          case xt.BVType(true, 8 | 16) => xt.BVWideningCast(extractTree(lhs), xt.BVType(true, 32))
          case xt.BVType(true, 32) => extractTree(lhs)
          case xt.BVType(true, 64) => xt.BVNarrowingCast(extractTree(lhs), xt.BVType(true, 32))
          case xt.FPType(8, 24) => xt.FPToBV(32, true, xt.RoundTowardZero, extractTree(lhs))
          case xt.FPType(11, 53) => xt.FPToBV(32, true, xt.RoundTowardZero, extractTree(lhs))
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toInt from $tpe")
        }

        case (tpe, "toLong", Seq()) => tpe match {
          case xt.BVType(true, 8 | 16 | 32 ) => xt.BVWideningCast(extractTree(lhs), xt.BVType(true, 64))
          case xt.BVType(true, 64) => extractTree(lhs)
          case xt.FPType(8, 24) => xt.FPToBV(64, true, xt.RoundTowardZero, extractTree(lhs))
          case xt.FPType(11, 53) => xt.FPToBV(64, true, xt.RoundTowardZero, extractTree(lhs))
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toLong from $tpe")
        }

        case (tpe, "toFloat", Seq()) => tpe match {
          case xt.BVType(true, 8 | 16 | 32 | 64 ) | xt.FPType(11, 53) =>
            xt.FPCast(8, 24, xt.RoundNearestTiesToEven, extractTree(lhs))
          case xt.FPType(8, 24) => extractTree(lhs)
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toFloat from $tpe")
        }

        case (tpe, "toDouble", Seq()) => tpe match {
          case xt.BVType(true, 8 | 16 | 32 | 64 ) | xt.FPType(8, 24) =>
            xt.FPCast(11, 53, xt.RoundNearestTiesToEven, extractTree(lhs))
          case xt.FPType(11, 53) => extractTree(lhs)
          case tpe => outOfSubsetError(tr, s"Unexpected cast .toDouble from $tpe")
        }

        case (tpe, name, args) =>
          outOfSubsetError(tr, s"Unsupported call to $name on ${lhs.show}")
      }
    }
    }
  }

  /** Inject casts for the methods toByte, toShort, toInt, toLong of the unsigned types */
  private def toSigned(e: xt.Expr, signed: Boolean, size1: Int, size2: Int): xt.Expr = {
    // already signed
    if (signed && size1 < size2) xt.BVWideningCast(e, xt.BVType(signed, size2)).copiedFrom(e)
    else if (signed && size1 > size2) xt.BVNarrowingCast(e, xt.BVType(signed, size2)).copiedFrom(e)
    else if (signed) e
    // unsigned
    else if (size1 < size2)
      xt.BVUnsignedToSigned(xt.BVWideningCast(e, xt.BVType(signed, size2)).copiedFrom(e)).copiedFrom(e)
    else if (size1 > size2)
      xt.BVUnsignedToSigned(xt.BVNarrowingCast(e, xt.BVType(signed, size2)).copiedFrom(e)).copiedFrom(e)
    else
      xt.BVUnsignedToSigned(e).copiedFrom(e)
  }

  /** Inject casts for the methods toUByte, toUShort, toUInt, toULong of the signed types: the value is
    * sign-extended or truncated, and its bits are reinterpreted as unsigned. Truncation is applied after the
    * reinterpretation, so that the checks of `--strict-arithmetic` require the value to fit in the unsigned type.
    */
  private def toUnsigned(e: xt.Expr, size1: Int, size2: Int): xt.Expr = {
    if (size1 < size2)
      xt.BVSignedToUnsigned(xt.BVWideningCast(e, xt.BVType(true, size2)).copiedFrom(e)).copiedFrom(e)
    else if (size1 > size2)
      xt.BVNarrowingCast(xt.BVSignedToUnsigned(e).copiedFrom(e), xt.BVType(false, size2)).copiedFrom(e)
    else
      xt.BVSignedToUnsigned(e).copiedFrom(e)
  }

  /** The name of the conversion methods to the unsigned types, with the size of the type */
  private object UnsignedConversion {
    def unapply(name: String): Option[Int] = name match {
      case "toUByte" => Some(8)
      case "toUShort" => Some(16)
      case "toUInt" => Some(32)
      case "toULong" => Some(64)
      case _ => None
    }
  }

  private def unsignedTypeName(size: Int): String = size match {
    case 8 => "UByte"
    case 16 => "UShort"
    case 32 => "UInt"
    case 64 => "ULong"
  }

  /** Extracts `l == r`.
    *
    * An unsigned value can only be compared with a value of the same type: on the JVM, comparing it with a number
    * of another type would compare that number with the signed representation of the unsigned value. The Scala
    * compiler already rejects comparisons with numbers (`Int`, `BigInt`, ...), as these have `CanEqual` instances.
    *
    * Two numbers are compared after the JVM's numeric promotion. A number compared with a value of another kind
    * (`Any`, a type parameter, `BigInt`, ...) is extracted as an equality at their least upper bound, which the
    * `EqualityCheck` phase rejects.
    */
  private def extractEquals(tr: tpd.Tree, l: tpd.Tree, r: tpd.Tree)(using dctx: DefContext): xt.Expr =
    (extractTree(l), extractType(l), extractTree(r), extractType(r)) match {
      case (bi @ xt.BVLiteral(true, _, _), _, e, xt.IntegerType()) => xt.Equals(xt.IntegerLiteral(bi.toBigInt).setPos(l.sourcePos), e)
      case (e, xt.IntegerType(), bi @ xt.BVLiteral(true, _, _), _) => xt.Equals(e, xt.IntegerLiteral(bi.toBigInt).setPos(r.sourcePos))

      case (l2, tpeL @ StrictBVType(_, _), r2, tpeR) =>
        if (tpeL == tpeR) xt.Equals(l2, r2)
        else outOfSubsetError(tr, "Unsigned values can only be compared with values of the same type.")
      case (l2, tpeL, r2, tpeR @ StrictBVType(_, _)) =>
        if (tpeL == tpeR) xt.Equals(l2, r2)
        else outOfSubsetError(tr, "Unsigned values can only be compared with values of the same type.")

      case (l2, tpeL, r2, tpeR) if isNumber(tpeL) != isNumber(tpeR) => xt.Equals(l2, r2)

      case _ => injectCasts(xt.Equals.apply)(l, r)
    }

  private def isNumber(tpe: xt.Type): Boolean = tpe match {
    case xt.BVType(_, _) | xt.FPType(_, _) => true
    case _ => false
  }

  /** Inject implicit widening casts according to the Java semantics (5.6.2. Binary Numeric Promotion).
   *  Also converts to floating-point versions of operators when necessary. */
  private def injectCasts(ctor: (xt.Expr, xt.Expr) => xt.Expr)
                         (lhs0: tpd.Tree, rhs0: tpd.Tree)
                         (using dctx: DefContext): xt.Expr = {
    injectCastsImpl(ctor)(lhs0, rhs0, shift = false)
  }

  /**
   *  Inject casts, special edition for shift operations.
   *
   *  NOTE In THEORY, the rhs needs to be promoted independently of lhs.
   *       In PRACTICE, Inox requires that both operands have the same type.
   *       [[CodeGeneration]] is applying a narrowing cast from Long to Int
   *       if needed. Here we add the opposite, and safe operation when lhs
   *       is a Long. We do not support shift operations when rhs is Long
   *       but lhs is a smaller BVType.
   */
  private def injectCastsForShift(ctor: (xt.Expr, xt.Expr) => xt.Expr)
                                 (lhs0: tpd.Tree, rhs0: tpd.Tree)
                                 (using dctx: DefContext): xt.Expr = {
    injectCastsImpl(ctor)(lhs0, rhs0, shift = true)
  }

  private def injectCastsImpl(ctor: (xt.Expr, xt.Expr) => xt.Expr)
                             (lhs0: tpd.Tree, rhs0: tpd.Tree, shift: Boolean)
                             (using dctx: DefContext): xt.Expr = {
    def checkBits(tr: tpd.Tree, tpe: xt.Type) = tpe match {
      case xt.BVType(_, 8 | 16 | 32 | 64) => // Byte, Short, Int or Long are ok
      case xt.BVType(_, s) => outOfSubsetError(tr, s"Unexpected integer of $s bits")
      case xt.FPType(8, 24) | xt.FPType(11, 53) => // Floats and Doubles are ok
      case xt.FPType(e, s) => outOfSubsetError(tr, s"Unexpected float of $e bit exponent and $s bit significand")
      case _ => // non-bitvector types are ok too
    }

    val lhs = extractTree(lhs0)
    val rhs = extractTree(rhs0)

    val ltpe = extractType(lhs0)(using dctx.setResolveTypes(true)).stripToplevelRefinement
    checkBits(lhs0, ltpe)
    val rtpe = extractType(rhs0)(using dctx.setResolveTypes(true)).stripToplevelRefinement
    checkBits(rhs0, rtpe)

    val id = { (e: xt.Expr) => e }
    val widen32 = { (e: xt.Expr) => xt.BVWideningCast(e, xt.BVType(true, 32).copiedFrom(e)).copiedFrom(e) }
    val widen64 = { (e: xt.Expr) => xt.BVWideningCast(e, xt.BVType(true, 64).copiedFrom(e)).copiedFrom(e) }
    val toFloat = { (e: xt.Expr) => xt.FPCast(8, 24, xt.RoundNearestTiesToEven.copiedFrom(e), e).copiedFrom(e) }
    val toDouble = { (e: xt.Expr) => xt.FPCast(11, 53, xt.RoundNearestTiesToEven.copiedFrom(e), e).copiedFrom(e) }

    val (lctor, rctor, tpe) = (ltpe, rtpe) match {
      case (xt.FPType(11, 53), xt.FPType(11, 53)) => (id, id, xt.FPType(11, 53))
      case (xt.FPType(11, 53), xt.FPType(_, _))   => (id, toDouble, xt.FPType(11, 53))
      case (xt.FPType(11, 53), xt.BVType(_, _))   => (id, toDouble, xt.FPType(11, 53))
      case (xt.FPType(_, _), xt.FPType(11, 53))   => (toDouble, id, xt.FPType(11, 53))
      case (xt.BVType(_, _), xt.FPType(11, 53))   => (toDouble, id, xt.FPType(11, 53))
      case (xt.FPType(8, 24), xt.FPType(8, 24))   => (id, id, xt.FPType(8, 24))
      case (xt.FPType(8, 24), xt.FPType(_, _))    => (id, toFloat, xt.FPType(8, 24))
      case (xt.FPType(8, 24), xt.BVType(_, _))    => (id, toFloat, xt.FPType(8, 24))
      case (xt.FPType(_, _), xt.FPType(8, 24))    => (toFloat, id, xt.FPType(8, 24))
      case (xt.BVType(_, _), xt.FPType(8, 24))    => (toFloat, id, xt.FPType(8, 24))

      case (xt.BVType(true, 64), xt.BVType(true, 64))          => (id, id, xt.BVType(true, 64))
      case (xt.BVType(true, 64), xt.BVType(true, _))           => (id, widen64, xt.BVType(true, 64))
      case (xt.BVType(true, _),  xt.BVType(true, 64)) if shift => outOfSubsetError(rhs0, s"Unsupported shift")
      case (xt.BVType(true, _),  xt.BVType(true, 64))          => (widen64, id, xt.BVType(true, 64))
      case (xt.BVType(true, 32), xt.BVType(true, 32))          => (id, id, xt.BVType(true, 32))
      case (xt.BVType(true, 32), xt.BVType(true, _))           => (id, widen32, xt.BVType(true, 32))
      case (xt.BVType(true, _),  xt.BVType(true, 32))          => (widen32, id, xt.BVType(true, 32))
      case (xt.BVType(true, _),  xt.BVType(true, _))           => (widen32, widen32, xt.BVType(true, 32))

      case (xt.BVType(_,_), _) | (_, xt.BVType(_,_)) | (xt.FPType(_,_), _) | (_, xt.FPType(_,_)) =>
        outOfSubsetError(lhs0, s"Unexpected combination of types: $ltpe and $rtpe")

      case (_, _) => (id, id, ltpe)
    }

    (ctor(lctor(lhs), rctor(rhs)), tpe) match {
      case (xt.Plus(lhs, rhs),           xt.FPType(_, _)) => xt.FPAdd(xt.RoundNearestTiesToEven, lhs, rhs)
      case (xt.Minus(lhs, rhs),          xt.FPType(_, _)) => xt.FPSub(xt.RoundNearestTiesToEven, lhs, rhs)
      case (xt.Times(lhs, rhs),          xt.FPType(_, _)) => xt.FPMul(xt.RoundNearestTiesToEven, lhs, rhs)
      case (xt.Division(lhs, rhs),       xt.FPType(_, _)) => xt.FPDiv(xt.RoundNearestTiesToEven, lhs, rhs)
      case (xt.Remainder(lhs, rhs),      xt.FPType(_, _)) =>
        outOfSubsetError(lhs0, "Floating point remainders are not supported.")
      case (xt.LessThan(lhs, rhs),       xt.FPType(_, _)) => xt.FPLessThan(lhs, rhs)
      case (xt.LessEquals(lhs, rhs),     xt.FPType(_, _)) => xt.FPLessEquals(lhs, rhs)
      case (xt.GreaterThan(lhs, rhs),    xt.FPType(_, _)) => xt.FPGreaterThan(lhs, rhs)
      case (xt.GreaterEquals(lhs, rhs),  xt.FPType(_, _)) => xt.FPGreaterEquals(lhs, rhs)
      case (xt.Equals(lhs, rhs),         xt.FPType(_, _)) => xt.FPEquals(lhs, rhs)
      case (e, _) => e
    }
  }

  /** Inject implicit widening cast according to the Java semantics (5.6.1. Unary Numeric Promotion) */
  private def injectCast(ctor: xt.Expr => xt.Expr)(e0: tpd.Tree)(using dctx: DefContext): xt.Expr = {
    val e = extractTree(e0)
    val etpe = extractType(e0)(using dctx.setResolveTypes(true))

    val id = { (e: xt.Expr) => e }
    val widen32 = { (e: xt.Expr) => xt.BVWideningCast(e, xt.Int32Type().copiedFrom(e)).copiedFrom(e) }

    val (ector, tpe) = etpe match {
      case xt.BVType(true, 8 | 16) => (widen32, xt.BVType(true, 32))
      case xt.BVType(true, 32 | 64) => (id, etpe)
      case xt.BVType(_, s) => outOfSubsetError(e0, s"Unexpected integer type of $s bits")
      case xt.FPType(8, 24) | xt.FPType(11, 53) => (id, etpe)
      case xt.FPType(e, s) => outOfSubsetError(e0, s"Unexpected float of $e bit exponent and $s bit significand")
      case _ => (id, etpe)
    }

    (ctor(ector(e)), tpe) match {
      case (xt.UMinus(e), xt.FPType(_, _)) => xt.FPUMinus(e)
      case (e, _) => e
    }
  }

  private def extractLocalClassType(tr: TypeRef, cid: Identifier, tps: List[xt.Type])
                                   (using dctx: DefContext, pos: SourcePosition): xt.LocalClassType = {

    val sym = tr.classSymbol
    val tparamsSyms = sym.typeParams.map(_.paramRef.typeSymbol)
    val tparams = extractTypeParams(tparamsSyms)

    assert(tparamsSyms.size == tparams.size)
    val tpCtx = dctx.copy(tparams = dctx.tparams ++ (tparamsSyms zip tparams).toOrderedMap)
    val parents = tr.parents.filter(isValidParentType(_)).map(extractType(_)(using tpCtx, pos))

    xt.LocalClassType(cid, tparams.map(xt.TypeParameterDef(_)), tps, parents)
  }

  private def extractType(t: tpd.Tree)(using dctx: DefContext): xt.Type = {
    extractType(t.tpe)(using dctx, t.sourcePos)
  }

  private val etCache = MutableOrderedMap[(Type, DefContext), xt.Type]()

  object StrictBVType {
    def unapply(tpe: xt.Type): Option[(Boolean, Int)] = tpe match {
      case xt.AnnotatedType(xt.BVType(signed, size), flags) if flags.contains(xt.StrictBV) =>
        Some((signed , size))
      case _ => None
    }
  }

  private def extractType(tpt: Type)(using dctx: DefContext, pos: SourcePosition): xt.Type =

    def restoreRefinements(base: xt.Type): xt.Type = {
      tpt.dealiasKeepRefiningAnnots match {
        case AnnotatedType(_, ExQualified(qualifier)) =>
          extractTree(qualifier) match
            case xt.ClassConstructor(xt.ClassType(id, _), List(xt.Lambda(Seq(arg), body))) => xt.RefinementType(arg.copy(tpe = base), body)
            case t => outOfSubsetError(tpt.typeSymbol.sourcePos, s"Malformed refinement: $t")
        case _ => base
      }
    }

    (tpt match {
      case NoType => xt.Untyped

      case AnnotatedType(tpe, ExQualified(qualifier)) =>
        extractTree(qualifier) match
          case xt.ClassConstructor(xt.ClassType(id, _), List(xt.Lambda(Seq(arg), body))) => xt.RefinementType(arg, body)
          case t => outOfSubsetError(tpt.typeSymbol.sourcePos, s"Malformed refinement: $t")

      case tpe if tpe.typeSymbol == defn.FloatClass       => xt.Float32Type()
      case tpe if tpe.typeSymbol == defn.DoubleClass      => xt.Float64Type()
      case tpe if tpe.typeSymbol == defn.CharClass        => xt.CharType()
      case tpe if tpe.typeSymbol == defn.ByteClass        => xt.Int8Type()
      case tpe if tpe.typeSymbol == defn.ShortClass       => xt.Int16Type()
      case tpe if tpe.typeSymbol == defn.IntClass         => xt.Int32Type()
      case tpe if tpe.typeSymbol == defn.LongClass        => xt.Int64Type()
      case tpe if tpe.typeSymbol == defn.BooleanClass     => xt.BooleanType()
      case tpe if tpe.typeSymbol == defn.UnitClass        => xt.UnitType()
      case tpe if tpe.typeSymbol == defn.NothingClass     => xt.NothingType()

      // `isRef` seems to be needed here instead of `==`, as the latter
      // seems to be too lax, and makes the whole test suite fail. - @romac
      case tpe if tpe.isRef(defn.AnyClass) || tpe.isRef(defn.ObjectClass) => xt.AnyType()

      case ct: ConstantType => extractType(ct.value.tpe)
      case TypeBounds(lo, hi) =>
        xt.TypeBounds(extractType(lo), extractType(hi), Seq.empty)
      case cet: ExprType => extractType(cet.resultType)

      // The Java exceptions, possibly through their aliases in the `scala` package, become Stainless classes
      case tpe if javaExceptions.contains(tpe.dealias.typeSymbol) =>
        xt.ClassType(getIdentifier(javaExceptions(tpe.dealias.typeSymbol)), Seq.empty).setPos(pos)

      case tpe if isBigIntSym(tpe.typeSymbol)        => restoreRefinements(xt.IntegerType())
      case tpe if isRealSym(tpe.typeSymbol)          => restoreRefinements(xt.RealType())
      case tpe if isStringSym(tpe.typeSymbol)        => restoreRefinements(xt.StringType())
      case tpe if isWrappedFloatSym(tpe.typeSymbol)  => restoreRefinements(xt.Float32Type())
      case tpe if isWrappedDoubleSym(tpe.typeSymbol) => restoreRefinements(xt.Float64Type())

      case AppliedType(tr: TypeRef, Seq(tp)) if isSetSym(tr.symbol) =>
        // We know the underlying is a set, but it may be hidden under an alias
        // just as for Tuple below
        val AppliedType(_, Seq(tp)) = tpt.dealias: @unchecked
        xt.SetType(extractType(tp))

      case AppliedType(tr: TypeRef, Seq(tp)) if isBagSym(tr.symbol) =>
        // We know the underlying is a bag, but it may be hidden under an alias
        // just as for Tuple below
        val AppliedType(_, Seq(tp)) = tpt.dealias: @unchecked
        xt.BagType(extractType(tp))

      case FrontendUnsignedType(size) =>
        xt.AnnotatedType(xt.BVType(false, size), Seq(xt.StrictBV))

      case AppliedType(tr: TypeRef, tps) if isMapSym(tr.symbol) =>
        // We know the underlying is a map, but it may be hidden under an alias
        // just as for Tuple below
        val AppliedType(_, tps) = tpt.dealias: @unchecked
        val Seq(from, to) = tps map extractType
        xt.MapType(from, xt.ClassType(getIdentifier(optionSymbol), Seq(to)).setPos(pos))

      case AppliedType(tr: TypeRef, tps) if isMutableMapSym(tr.symbol) =>
        // We know the underlying is a map, but it may be hidden under an alias
        // just as for Tuple below
        val AppliedType(_, tps) = tpt.dealias: @unchecked
        val Seq(from, to) = tps map extractType
        xt.MutableMapType(from, to)

      case AppliedType(tr: TypeRef, tps) if TupleSymbol.unapply(tr.classSymbol).isDefined =>
        // We know the underlying is a tuple, but it may be hidden under an alias
        // such as type Pair[R] = (R, R)
        // Using the above `tps` is incorrect in presence of alias
        // (for Pair[Int], we would just get tps = Seq(Int) instead of Seq(Int, Int))
        // Instead, we dealias the type and use these tps
        val AppliedType(_, theTps) = tpt.dealias: @unchecked
        xt.TupleType(theTps map extractType)

      case AppliedType(tr: TypeRef, Seq(tp)) if isArrayClassSym(tr.symbol) =>
        xt.ArrayType(extractType(tp))

      case fo @ ExFunctionOf(from, to) =>
        xt.FunctionType(from map extractType, extractType(to))

      case tr @ TypeRef(_, _) if dctx.tparams contains tr.symbol =>
        dctx.tparams(tr.symbol)

      case tt @ TypeRef(_, _) if tt.symbol.isClass =>
        val sym = tt.symbol.asClass
        val id = getIdentifier(sym)
        val tparams = sym.typeParams.map { sym =>
          xt.TypeParameter(getIdentifier(sym), Seq())
        }
        dctx.localClasses.get(id) match {
          case Some(lcd) => extractLocalClassType(tt, lcd.id, tparams)
          case None => memberClassType(xt.ClassType(id, tparams).setPos(pos), sym, tt.prefix)
        }

      case AppliedType(tt @ TypeRef(_, _), args) if tt.symbol.isClass =>
        val sym = tt.symbol.asClass
        val id = getIdentifier(sym)
        dctx.localClasses.get(id) match {
          case Some(lcd) => extractLocalClassType(tt, lcd.id, args map extractType)
          case None => memberClassType(xt.ClassType(id, args map extractType).setPos(pos), sym, tt.prefix)
        }

      // The type that a pattern binds for a wildcard argument, as `?1` in `case b: Box[?]`, is any type
      // within its bounds, as the wildcard itself is
      case tr: TypeRef if tr.symbol.isPatternBound =>
        extractType(tr.symbol.info)

      // This case must come before the two below: isAbstractOrAliasType is also true for
      // opaque aliases, but widenDealiasKeepRefiningAnnots does not unfold them outside
      // their defining scope, so they would be extracted symbolically instead of resolved.
      case tr: TypeRef if dctx.resolveTypes && tr.symbol.isOpaqueAlias =>
        extractType(tr.translucentSuperType)

      case tr: TypeRef if dctx.resolveTypes && tr.symbol.isAbstractOrAliasType =>
        extractType(tr.widenDealiasKeepRefiningAnnots)(using dctx.setResolveTypes(tr != tr.widenDealiasKeepRefiningAnnots), pos)

      case tr @ TypeRef(prefix, _) if tr.symbol.isAbstractOrAliasType || tr.symbol.isOpaqueAlias =>
        val selector = extractPrefix(prefix)
        xt.TypeApply(xt.TypeSelect(selector, getIdentifier(tr.symbol)), Seq.empty)

      // As for the unapplied opaque alias case above: opaque aliases must be
      // resolved via their translucent super type (beta-reduced with the type
      // arguments), which widenDealiasKeepRefiningAnnots does not reveal
      // outside their defining scope.
      case at @ AppliedType(tr: TypeRef, _) if dctx.resolveTypes && tr.symbol.isOpaqueAlias =>
        extractType(at.translucentSuperType)

      case at@AppliedType(tr @ TypeRef(prefix, _), args) if dctx.resolveTypes && tr.symbol.isAbstractOrAliasType =>
        extractType(at.derivedAppliedType(tr.widenDealiasKeepRefiningAnnots, args))(using dctx.setResolveTypes(tr != tr.widenDealiasKeepRefiningAnnots), pos)

      case AppliedType(tr @ TypeRef(prefix, _), args) if tr.symbol.isAbstractOrAliasType || tr.symbol.isOpaqueAlias =>
        val selector = extractPrefix(prefix)
        xt.TypeApply(xt.TypeSelect(selector, getIdentifier(tr.symbol)), args map extractType)

      case tt: ThisType =>
        val id = getIdentifier(tt.tref.symbol)
        val params = tt.tref.symbol.typeParams.map(dctx.tparams)
        dctx.localClasses.get(id) match {
          case Some(lcd) => extractLocalClassType(tt.tref, lcd.id, params)
          case None => xt.ClassType(id, params)
        }

      // The type of `super` in a class with a single parent that Stainless extracts may still be an
      // intersection: `Object & T` for a class extending a trait `T` (with `Product & Serializable` for a
      // case class). It is then the type of that parent.
      case st @ SuperType(thisTpe, superTpe) =>
        def components(tp: Type): Seq[Type] = tp match {
          case AndType(l, r) => components(l) ++ components(r)
          case _ => Seq(tp)
        }
        components(superTpe).filter(isValidParentType(_)) match {
          case Seq(parent) => extractType(parent)
          case _ => extractType(superTpe)
        }

      /////////////

      case tr @ TypeRef(ref: TermParamRef, _) if dctx.depParams contains ref.paramName =>
        val vd = dctx.depParams(ref.paramName).setPos(pos)
        val selector = getIdentifier(tr.symbol)
        xt.TypeApply(xt.TypeSelect(Some(vd.toVariable), selector).setPos(pos), Seq.empty)

      case tt @ TypeRef(prefix: TermRef, name) if prefix.underlying.classSymbol.typeParams.exists(_.name == name) =>
        extractType(TypeRef(prefix.widenTermRefExpr, name))

      case tt @ TypeRef(prefix, name) if prefix.classSymbol.typeParams.exists(_.name == name) =>
        val idx = prefix.classSymbol.typeParams.indexWhere(_.name == name)
        (extractType(prefix), idx) match {
          case (xt.MapType(from, ct @ xt.ClassType(id, Seq(to))), 1) => to
          case (tp @ xt.NAryType(tps, _), _) => tps(idx)
          case (_, _) => throw MatchError(s"Cannot extract type ref $name with prefix $prefix", pos)
        }

      ///////////////

      // Dependent function type
      case tp: RefinedType if defn.isFunctionType(tp) =>
        val mt = tp.refinedInfo.asInstanceOf[MethodType]

        val vds = (mt.paramNames zip mt.paramInfos) map { case (name, tpe) =>
          xt.ValDef(SymbolIdentifier(name.mangledString), extractType(tpe), Seq.empty)
        }

        val rctx = dctx.withDepParams(mt.paramNames zip vds)
        val resultType = extractType(mt.resultType)(using rctx, pos)

        xt.PiType(vds, resultType)

      case RefinedType(p, name, tpe) =>
        val idx = p.classSymbol.typeParams.indexWhere(_.name == name)
        (extractType(p), idx) match {
          case (xt.MapType(from, ct @ xt.ClassType(id, Seq(to))), 1) =>
            xt.MapType(from, xt.ClassType(id, Seq(extractType(tpe))).copiedFrom(ct))
          case (xt.NAryType(tps, recons), _) if idx >= 0 =>
            recons(tps.updated(idx, extractType(tpe)))
          case (_, _) => throw MatchError(s"Cannot extract refined type $name in $p", pos)
        }

      case at @ AppliedType(tr: TypeRef, args) if tr.symbol.info.isTypeAlias && dctx.resolveTypes =>
        extractType(at.widenDealiasKeepRefiningAnnots)

      case at @ AppliedType(tr: TypeRef, args) if tr.symbol.info.isTypeAlias =>
        xt.TypeApply(xt.TypeSelect(None, getIdentifier(tr.symbol)), args map extractType)

      case tt @ TermRef(_, _) if tt.symbol `isAllOf` EnumCase =>
        xt.ClassType(getEnumTypeIdentifier(tt.symbol), Seq.empty)

      case tt @ TermRef(_, _) if dctx.resolveTypes =>
        extractType(tt.widenDealiasKeepRefiningAnnots)

      case tt @ TermRef(_, _) =>
        extractType(tt.widenTermRefExpr)

      case AndType(tp, prod) if prod.typeSymbol == defn.ProductClass => extractType(tp)
      case AndType(prod, tp) if prod.typeSymbol == defn.ProductClass => extractType(tp)
      case AndType(tp, prod) if defn.isProductClass(prod.typeSymbol) => extractType(tp)
      case AndType(prod, tp) if defn.isProductClass(prod.typeSymbol) => extractType(tp)
      case AndType(tp, ser) if ser.typeSymbol == defn.SerializableClass => extractType(tp)
      case AndType(ser, tp) if ser.typeSymbol == defn.SerializableClass => extractType(tp)

      case ot: OrType => extractType(ot.join)

      case pp @ TypeParamRef(binder, num) =>
        dctx.tparams.collect { case (k, v) if k.name == pp.paramName => v }.lastOption.getOrElse {
          outOfSubsetError(tpt.typeSymbol.sourcePos, s"Stainless does not support type ${tpt.show} in context ${dctx.tparams}")
        }

      case tp: TypeVar => extractType(tp.stripTypeVar)

      case AnnotatedType(tpe, ExIndexedAt(n)) =>
        xt.AnnotatedType(extractType(tpe), Seq(xt.IndexedAt(extractTree(n))))

      case AnnotatedType(tpe, _) => extractType(tpe)

      case SkolemType(_) => skolemError(tpt.typeSymbol.sourcePos)

      case _ =>
        if (tpt ne null) {
          outOfSubsetError(tpt.typeSymbol.sourcePos, s"Stainless does not support type ${tpt.show}")
        } else {
          outOfSubsetError(NoSourcePosition, "Tree with null-pointer as type found")
        }
    }).setPos(pos)

  private def extractPrefix(prefix: Type)(using dctx: DefContext, pos: SourcePosition): Option[xt.Expr] = {
    val sym = prefix match {
      case t: TermRef => t.symbol
      case t: ThisType => t.tref.symbol
      case _ => NoSymbol
    }
    prefix match {
      case _ if (sym `is` Module) || (sym `is` ModuleClass) =>
        None
      case thiss: ThisType =>
        val id = getIdentifier(sym)
        dctx.localClasses.get(id) match {
          case Some(lcd) => Some(xt.LocalThis(extractType(thiss).asInstanceOf[xt.LocalClassType]))
          case None => Some(extractThis(thiss.cls, extractType(thiss).asInstanceOf[xt.ClassType]))
        }
      case _: SingletonType =>
        dctx.vars.get(sym).map(e => e())
      case _ => None
    }
  }

  private def mkZeroForPrimitive(tp: xt.Type): Option[xt.Expr] = tp match {
    case xt.BooleanType() => Some(xt.BooleanLiteral(false))
    case xt.BVType(signed, size) => Some(xt.BVLiteral(signed, 0, size))
    case xt.CharType() => Some(xt.CharLiteral(0.toChar))
    case xt.FPType(exponent, significand) => Some(xt.FPLiteral.plusZero(exponent, significand))
    case _ => None
  }

  // @extern function may contain constructs that are not supported by Stainless.
  // However, we must be sure that we have captured all contracts.
  // For instance, the following function uses the `.toString` method that we do not support:
  //   @extern
  //   def f(x: BigInt, y: BigInt): Unit = {
  //     require(x >= 10)
  //     val t = x.toString
  //     ...
  //   }
  // We will recognize the `require(x >= 10)` as a spec.
  // The extraction will stop at `val t = x.toString` and replace it (and the rest of the function) with a NoTree.
  // This is fine if there is no further specs, as the body of @extern function are meant to be removed anyway.
  // On the other hand, if a spec appears further, that spec won't be extracted, which is problematic because
  // the implementation may rely on such assumption.
  // For instance, the `require(x >= y)` will be dropped
  //   @extern
  //   def f(x: BigInt, y: BigInt): Unit = {
  //     require(x >= 10)
  //     val t = x.toString
  //     require(x >= y)
  //     ...
  //   }
  // Here, the `t` does not interfere with the below require, but in general, specs cannot always be faithfully extracted
  // in presence of previously-encountered unsupported features.
  private def checkNoSpecsRemaining(tree: tpd.Tree): Unit = {
    val traverser = new tpd.TreeTraverser {
      override def traverse(tree: tpd.Tree)(using DottyContext): Unit = tree match {
        case ExRequiredExpression(_, _) =>
          outOfSubsetError(tree, s"This require cannot be extracted due to encountering an unsupported feature before.")

        case ExEnsuredExpression(_, _, _) =>
          outOfSubsetError(tree, s"This ensure cannot be extracted due to encountering an unsupported feature before.")

        case ExReadsExpression(_) =>
          outOfSubsetError(tree, s"This reads cannot be extracted due to encountering an unsupported feature before.")

        case ExModifiesExpression(_) =>
          outOfSubsetError(tree, s"This modifies cannot be extracted due to encountering an unsupported feature before.")

        case _ => traverseChildren(tree)
      }
    }
    traverser.traverse(tree)
  }

  object ExExportedSymbol {
    def unapply(tr: tpd.Tree): Option[(Seq[Symbol], tpd.Tree, Seq[tpd.Tree], Seq[tpd.Tree])] = {
      val sym = tr.symbol
      exportedSymsMapping.get(sym) match {
        case Some(path) =>
          tr match {
            case ExCall(Some(recv), _, tps, args) => Some((path, recv, tps, args))
            case _ => outOfSubsetError(tr, s"Stainless does not support use of exported symbol in this context:\n${tr.show}")
          }
        case None => None
      }
    }
  }
}
