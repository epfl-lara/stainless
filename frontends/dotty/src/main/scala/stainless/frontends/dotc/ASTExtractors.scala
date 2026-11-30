package stainless
package frontends.dotc

import scala.language.implicitConversions
import scala.annotation.tailrec
import dotty.tools.dotc._
import ast.tpd
import ast.Trees._
import core.Contexts.{NoContext, Context => DottyContext}
import core.NameKinds
import core.Constants._
import core.Names._
import core.NameOps._
import core.StdNames._
import core.Symbols._
import core.Types._
import core.Flags._
import core.Annotations._
import util.SourcePosition

import scala.collection.mutable.{Map => MutableMap}

trait ASTExtractors {
  val dottyCtx: DottyContext
  given DottyContext = dottyCtx

  def classFromName(nameStr: String): ClassSymbol = requiredClass(typeName(nameStr))
  def moduleFromName(nameStr: String): TermSymbol = requiredModule(typeName(nameStr))

  // Classes we ignore when considering the parents of a given class.
  lazy val ignoredClasses = Set(
    defn.ObjectType,
    defn.EnumClass.typeRef,
    defn.SerializableType,
    defn.ProductClass.typeRef,
    defn.Mirror_ProductClass.typeRef,
    defn.Mirror_SumClass.typeRef,
    defn.SingletonType,
    defn.Mirror_SingletonClass.typeRef,
    defn.AnyRefType,
    defn.AnyValType,
  )

  /** Values parameters and arguments of these types are stripped when
    * extracting code to Inox.
    */
  lazy val ignoredParameterTypes = Set(
    defn.ClassTagClass,
  )

  /** Should parameters and arguments of type `tp` be ignored during extraction?
    */
  def isIgnoredParameterType(tp: Type): Boolean =
    ignoredParameterTypes.exists(tp.derivesFrom(_))

  // Annotations that are propagated to symbols owned by an owner containing these.
  // Note: we do not necessarily want @opaque/@inlineOnce function to have their inner functions
  // automatically annotated with @opaque/@inlineOnce, we therefore leave them out
  private val propagatedAnnotations: Set[String] = Set(
    "stainless.annotation.ignore",
    "stainless.annotation.library",
    "stainless.annotation.extern",
    "stainless.annotation.dropVCs",
    "stainless.annotation.pure",
    "stainless.annotation.wrapping",
    "stainless.annotation.keep",
    "stainless.annotation.keepFor",
    "stainless.annotation.cCode.drop"
  )
  private val ghostAnnot: String = "stainless.annotation.ghost"

  def isIgnored(tp: Type): Boolean = ignoredClasses.exists(_ frozen_=:= tp)

  def getAnnotations(sym: Symbol, ignoreOwner: Boolean = false): Seq[(String, Seq[tpd.Tree])] = {
    if (sym eq NoSymbol)
      return Seq.empty

    // Macro stubs (e.g. StringContext.s/f) are excluded even when `erased`: see the matching note
    // on FragmentChecker.GhostManagement.hasGhostAnnotation.
    val erased = if (sym.isEffectivelyErased && !(sym `is` Inline) && !(sym `is` Macro)) Seq(("ghost", Seq.empty[tpd.Tree])) else Seq()
    val selfs = sym.annotations
    val owners =
      if (ignoreOwner) List.empty[Annotation]
      else sym.ownersIterator.drop(1) // drop(1) to skip `sym` itself
        .zipWithIndex
        .flatMap { case (owner, ix) =>
          owner.annotations.filter { annot =>
            val annotNme = annot.symbol.fullName.toString
            // Keep this annotation if is either an annotation to propagate (`propagatedAnnotations`)
            // or if it's a @ghost that applies to a method whose direct owner is a class (ix == 0 and owner.isClass).
            propagatedAnnotations(annotNme) || (annotNme == ghostAnnot && ix == 0 && (sym `is` Method) && owner.isClass)
          }
        }.toList
    val companions = List(sym.denot.companionModule).filter(_ ne NoSymbol).flatMap(_.annotations)
    erased ++ (for {
      a <- selfs ++ owners ++ companions
      name = a.symbol.showFullName
        .replace(".package.", ".")
    } yield {
      if (name `startsWith` "stainless.annotation.") {
        val shortName = name drop "stainless.annotation.".length
        Some(shortName, a.arguments)
      } else if (name == "inline" || name == "scala.inline") {
        Some("inline", a.arguments)
      } else {
        None
      }
    }).flatten.foldLeft[(Set[String], Seq[(String, Seq[tpd.Tree])])]((Set(), Seq())) {
      case (acc @ (keys, _), (key, _)) if keys contains key => acc
      case ((keys, seq), (key, args)) => (keys + key, seq :+ (key -> args))
    }._2
  }

  implicit def dottyPosToInoxPos(p: SourcePosition): inox.utils.Position = scala.util.Try({
    if (!p.exists) {
      inox.utils.NoPosition
    } else if (p.start != p.end) {
      inox.utils.RangePosition(p.startPos.line + 1, p.startPos.column + 1, p.startPos.point,
        p.endPos.line + 1, p.endPos.column + 1, p.endPos.point,
        dottyCtx.source.file.file)
    } else {
      inox.utils.OffsetPosition(p.startPos.line + 1, p.startPos.column + 1, p.startPos.point, dottyCtx.source.file.file)
    }
  }).toOption.getOrElse(inox.utils.NoPosition)

  // Well-known symbols that we match on

  protected lazy val scalaAnySym  = classFromName("scala.Any")
  protected lazy val scalaMapSym  = classFromName("scala.collection.immutable.Map")
  protected lazy val scalaSetSym  = classFromName("scala.collection.immutable.Set")
  protected lazy val scalaListSym = classFromName("scala.collection.immutable.List")

  protected lazy val scalaProductClassSym = classFromName("scala.Product")

  protected lazy val exceptionSym = classFromName("stainless.lang.Exception")

  /** The Java exceptions that are extracted as Stainless library classes (see `stainless/lang/JavaExceptions.scala`).
    *
    * They are looked up only if defined, as the library may not be part of the compiled program.
    */
  protected lazy val javaExceptions: Map[Symbol, ClassSymbol] = {
    val named = Seq(
      "java.lang.RuntimeException",
      "java.lang.IllegalArgumentException",
      "java.lang.IllegalStateException",
      "java.lang.UnsupportedOperationException",
      "java.lang.ArithmeticException",
      "java.lang.IndexOutOfBoundsException",
      "java.util.NoSuchElementException",
    ).map(java => java -> ("stainless.lang." + java.split('.').last))
    val all = Seq(
      "java.lang.Throwable" -> "stainless.lang.Exception",
      "java.lang.Exception" -> "stainless.lang.Exception",
    ) ++ named
    all.flatMap { (java, stainless) =>
      val (javaSym, stainlessSym) = (getClassIfDefined(java), getClassIfDefined(stainless))
      if (javaSym.exists && stainlessSym.exists) Some(javaSym -> stainlessSym.asClass) else None
    }.toMap
  }

  protected lazy val setSym         = classFromName("stainless.lang.Set")
  protected lazy val mapSym         = classFromName("stainless.lang.Map")
  protected lazy val mutableMapSym  = classFromName("stainless.lang.MutableMap")
  protected lazy val bagSym         = classFromName("stainless.lang.Bag")
  protected lazy val realSym        = classFromName("stainless.lang.Real")
   protected lazy val cellSym       = classFromName("stainless.lang.Cell")

  protected lazy val unsignedModuleClass = moduleFromName("stainless.math.Unsigned").moduleClass
  private lazy val unsignedTypeNames = Seq("UByte" -> 8, "UShort" -> 16, "UInt" -> 32, "ULong" -> 64)
  /** The opaque types `UByte`, `UShort`, `UInt` and `ULong` of `stainless.math.Unsigned`, with their size. */
  protected lazy val unsignedTypeSyms: Map[Symbol, Int] = unsignedTypeNames.map { (name, size) =>
    unsignedModuleClass.info.decl(typeName(name)).symbol -> size
  }.toMap
  /** The (module classes of the) companion objects of these types, with the size of the type. */
  protected lazy val unsignedCompanionSyms: Map[Symbol, Int] = unsignedTypeNames.map { (name, size) =>
    unsignedModuleClass.info.decl(termName(name)).symbol.moduleClass -> size
  }.toMap
  /** The `@extern` functions of `stainless.math.UnsignedStrings` that stand for `toStringUnsigned`, by size. */
  protected lazy val unsignedToStringSyms: Map[Int, Symbol] = {
    val stringsModuleClass = moduleFromName("stainless.math.UnsignedStrings").moduleClass
    unsignedTypeNames.map { (name, size) =>
      size -> stringsModuleClass.info.decl(termName(name.toLowerCase + "ToString")).symbol
    }.toMap
  }

  protected lazy val optionSymbol = classFromName("stainless.lang.Option")
  protected lazy val someSymbol   = classFromName("stainless.lang.Some")
  protected lazy val noneSymbol   = classFromName("stainless.lang.None")

  protected lazy val listSymbol = classFromName("stainless.collection.List")
  protected lazy val consSymbol = classFromName("stainless.collection.Cons")
  protected lazy val nilSymbol  = classFromName("stainless.collection.Nil")

  protected lazy val covListSymbol = classFromName("stainless.covcollection.List")
  protected lazy val covConsSymbol = classFromName("stainless.covcollection.::")
  protected lazy val covNilSymbol  = moduleFromName("stainless.covcollection.Nil").moduleClass

  /** Classes and objects of the Scala standard library that are extracted as their model in the
    * Stainless library. The model has the members of the Scala class it stands for, under the
    * same names and with the same shape, and they are the ones that get verified.
    */
  protected lazy val libraryModels: Map[Symbol, Symbol] = {
    def classModel(scala: String, model: String) = Seq(
      classFromName(scala) -> classFromName(model),
      classFromName(scala).companionModule.moduleClass -> classFromName(model).companionModule.moduleClass
    )
    def objectModel(scala: String, model: String) = Seq(
      moduleFromName(scala).moduleClass -> moduleFromName(model).moduleClass
    )
    (
      classModel("scala.Option", "stainless.covcollection.Option") ++
      classModel("scala.Some", "stainless.covcollection.Some") ++
      objectModel("scala.None", "stainless.covcollection.None") ++
      classModel("scala.collection.immutable.List", "stainless.covcollection.List") ++
      classModel("scala.collection.immutable.::", "stainless.covcollection.::") ++
      objectModel("scala.collection.immutable.Nil", "stainless.covcollection.Nil") ++
      // A sequence is a list: the model has no other implementation of `Seq`
      classModel("scala.collection.immutable.Seq", "stainless.covcollection.List") ++
      classModel("scala.collection.Seq", "stainless.covcollection.List") ++
      classModel("scala.util.Either", "stainless.covcollection.Either") ++
      classModel("scala.util.Left", "stainless.covcollection.Left") ++
      classModel("scala.util.Right", "stainless.covcollection.Right")
    ).filter((scala, model) => scala.exists && model.exists).toMap
  }

  /** Whether `sym` is a value that stands for a Scala standard library object that has a model,
    * such as `scala.Nil`, which is a value of the `scala` package and not the object itself.
    */
  protected def isLibraryModelAlias(sym: Symbol): Boolean =
    sym.exists && sym.isTerm && !(sym `is` Module) && !(sym `is` Method) && sym.isStableMember &&
    (sym.owner eq defn.ScalaPackageClass.info.decl(nme.PACKAGE).symbol.moduleClass) &&
    (sym.info.widen.classSymbol `is` ModuleClass) && !sym.info.widen.classSymbol.companionClass.exists &&
    libraryModels.contains(sym.info.widen.classSymbol)

  /** Whether `sym` is a Scala standard library class or object that has a model. */
  protected def hasLibraryModel(sym: Symbol): Boolean = libraryModels.contains(sym)

  /** The symbol of the Stainless library that models `sym`, or `sym` itself when it doesn't belong
    * to a modelled class. A member is looked up by name in the model of the class of `receiver`
    * when there is one, since most methods of the Scala collections are inherited from traits
    * that have no model of their own. Returns `NoSymbol` when the model has no such member.
    */
  protected def libraryModelOf(sym: Symbol, receiver: Option[Type] = None): Symbol = {
    def sameShape(model: Symbol): Boolean = {
      def shape(s: Symbol) = (s.info.typeParams.size, s.info.paramInfoss.map(_.size).filter(_ > 0))
      shape(sym) == shape(model)
    }

    if (!sym.exists) sym
    else libraryModels.get(sym) match {
      case Some(model) => model
      case None if (sym `is` Module) && libraryModels.contains(sym.moduleClass) =>
        libraryModels(sym.moduleClass).sourceModule
      case None if sym.owner.isClass =>
        val owner = receiver
          .map(_.widenDealias.classSymbol)
          .filter(libraryModels.contains)
          .orElse(Some(sym.owner).filter(libraryModels.contains))
        owner.map(libraryModels) match {
          case None => sym
          case Some(model) if sym.isPrimaryConstructor => model.primaryConstructor
          case Some(model) if sym.isType && (sym `is` TypeParam) =>
            val index = sym.owner.typeParams.indexOf(sym)
            if (index >= 0 && index < model.typeParams.size) model.typeParams(index) else NoSymbol
          case Some(model) =>
            model.info.member(sym.name).alternatives.map(_.symbol).filter(sameShape) match {
              case List(member) => member
              case _ => NoSymbol
            }
        }
      case None => sym
    }
  }

  protected lazy val optionClassSym     = classFromName("scala.Option")
  protected lazy val arraySym           = classFromName("scala.Array")
  protected lazy val someClassSym       = classFromName("scala.Some")
  protected lazy val bigIntSym          = classFromName("scala.math.BigInt")
  protected lazy val stringSym          = classFromName("java.lang.String")
  protected lazy val wrappedFloatSym    = classFromName("stainless.lang.WrappedFloat")
  protected lazy val wrappedDoubleSym   = classFromName("stainless.lang.WrappedDouble")

  protected def functionTraitSym(i:Int) = {
    require(0 <= i && i <= 22)
    classFromName("scala.Function" + i)
  }

  def isTuple(sym: Symbol, size: Int): Boolean = {
    (size > 0 && size <= 22) && {
      (sym == classFromName(s"scala.Tuple$size")) ||
      (sym == moduleFromName(s"scala.Tuple$size"))
    }
  }

  object TupleSymbol {
    // It is particularly time expensive so we cache this.
    private val cache = MutableMap[Symbol, Option[Int]]()
    private val cardinality = """Tuple(\d{1,2})""".r
    def unapply(sym: Symbol): Option[Int] = cache.getOrElse(sym, {
      // First, extract a guess about the cardinality of the Tuple.
      // Then, confirm that this is indeed a regular Tuple.
      val name = sym.originalName.toString
      val res = name match {
        case cardinality(i) if isTuple(sym, i.toInt) => Some(i.toInt)
        case _ => None
      }

      cache(sym) = res
      res
    })

    def unapply(tpe: Type): Option[Int] = tpe.classSymbols.collectFirst { case TupleSymbol(i) => i }

    def unapply(tree: tpd.Tree): Option[Int] = unapply(tree.tpe)
  }

  def isBigIntSym(sym: Symbol) : Boolean = getResolvedTypeSym(sym) == bigIntSym

  def isStringSym(sym: Symbol) : Boolean = getResolvedTypeSym(sym) match { case `stringSym` => true case _ => false }

  def isWrappedFloatSym(sym: Symbol): Boolean = getResolvedTypeSym(sym) == wrappedFloatSym

  def isWrappedDoubleSym(sym: Symbol): Boolean = getResolvedTypeSym(sym) == wrappedDoubleSym

  // Resolve type aliases
  def getResolvedTypeSym(sym: Symbol): Symbol = {
    if (sym.isAliasType) {
      getResolvedTypeSym(sym.info.resultType.typeSymbol)
    } else {
      sym
    }
  }

  def isAnySym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == scalaAnySym
  }

  def isSetSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == setSym
  }

  def isMapSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == mapSym
  }

  def isMutableMapSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == mutableMapSym
  }

  def isBagSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == bagSym
  }

  def isRealSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == realSym
  }

  def isCellSym(sym: Symbol): Boolean = {
    getResolvedTypeSym(sym) == cellSym
  }

  def isScalaSetSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == scalaSetSym
  }

  def isScalaListSym(sym: Symbol): Boolean = {
    getResolvedTypeSym(sym) == scalaListSym
  }

  def isScalaMapSym(sym: Symbol) : Boolean = {
    getResolvedTypeSym(sym) == scalaMapSym
  }

  def isOptionClassSym(sym : Symbol) : Boolean = {
    sym == optionClassSym || sym == someClassSym
  }

  def isFunction(sym: Symbol, i: Int) : Boolean = {
    0 <= i && i <= 22 && sym == functionTraitSym(i)
  }

  def isArrayClassSym(sym: Symbol): Boolean = sym == arraySym

  def hasIntType(t: tpd.Tree) = {
    t.tpe frozen_<:< defn.IntClass.info
  }

  def hasBigIntType(t: tpd.Tree) = isBigIntSym(t.tpe.typeSymbol)

  /** Whether `t` is an `Int` or a `Long`, including a union of their literal types, such as the type of
    * `if c then 1 else 0`.
    */
  def hasIntOrLongType(t: tpd.Tree): Boolean =
    (t.tpe frozen_<:< defn.IntType) || (t.tpe frozen_<:< defn.LongType)

  def hasStringType(t: tpd.Tree) = isStringSym(t.tpe.typeSymbol)

  private lazy val bvtypes = Set(defn.ByteType, defn.ShortType, defn.IntType, defn.LongType)

  def hasBVType(t: tpd.Tree) = bvtypes.exists(bv => t.tpe frozen_<:< bv)

  private lazy val fptypes = Set(defn.FloatType, defn.DoubleType)

  def hasFPType(t: tpd.Tree) = fptypes.exists(fp => t.tpe frozen_<:< fp)

  def hasNumericType(t: tpd.Tree): Boolean = hasBigIntType(t) || hasBVType(t) || hasRealType(t) || hasFPType(t)

  def hasRealType(t: tpd.Tree) = isRealSym(t.tpe.typeSymbol)

  def hasBooleanType(t: tpd.Tree) = t.tpe frozen_<:< defn.BooleanType

  def isDefaultGetter(sym: Symbol) = {
    (sym `is` Synthetic) && sym.name.isTermName && sym.name.toTermName.toString.contains("$default$")
  }

  def isCopyMethod(sym: Symbol) = {
    (sym `is` Synthetic) && sym.name.isTermName && sym.name.toTermName.toString.startsWith("copy")
  }

  /** Whether `sym` is an object defined in the body of a class or trait (or of such an object), or the class of
    * such an object.
    *
    * Stainless extracts these objects as member classes without fields (see `stainless.extraction.xlang.MemberClasses`).
    */
  def isMemberObject(sym: Symbol): Boolean = sym.exists && (sym `is` Module) && {
    val cls = if (sym.isClass) sym else sym.moduleClass
    cls.exists && cls.owner.isClass && !(cls.owner `is` Package) && (!(cls.owner `is` ModuleClass) || isMemberObject(cls.owner))
  }

  def canExtractSynthetic(sym: Symbol) = {
    (sym `is` Implicit) ||
    isDefaultGetter(sym) ||
    isCopyMethod(sym)
  }

  import AuxiliaryExtractors._
  import ExpressionExtractors._
  import StructuralExtractors._

  // Actual extractors

  object AuxiliaryExtractors {
    object ExSelected {
      def unapplySeq(select: tpd.Select): Option[Seq[String]] = select match {
        case Select(This(tname), name) =>
          Some(Seq(tname.toString, name.toString))
        case Select(from: tpd.Select, name) =>
          unapplySeq(from).map(seq => seq :+ name.toString)
        case Select(from: tpd.Ident, name) =>
          Some(Seq(from.toString, name.toString))
        case _ => None
      }
    }

    object ExNamed {
      def unapply(name: Name): Option[String] = Some(name.toString)
    }

    object ExSymbol {
      def unapplySeq(arg: Any): Option[Seq[String]] = arg match {
        case (t: Tree[_]) => Some(t.symbol.fullName.toString.split('.').toSeq)
        case sym: Symbol => Some(sym.fullName.toString.split('.').toSeq)
      }
    }
  }

  object ExpressionExtractors {

    object ExIdentifier {
      def unapply(tree: tpd.Tree): Option[(Symbol, tpd.Ident)] = tree match {
        case i: tpd.Ident => Some((i.symbol, i))
        case _ => None
      }
    }

    object ExThis {
      def unapply(tree: tpd.Tree): Option[(Symbol, tpd.This)] = tree match {
        case thiz: tpd.This => Some((thiz.symbol, thiz))
        case _ => None
      }
    }

    object ExTyped {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Typed(e,t) => Some((e, t))
        case _ => None
      }
    }

    /**
      * Matches selections of `final val` whose definition is a literal.
      * For instance, a tree representing `Int.MaxValue` would match this
      * extractor and give 2147483647.
      */
    object ExEffectivelyLiteral {
      def unapply(tree: tpd.Tree): Option[tpd.Literal] = tree match {
        case sel@Select(Ident(_), _) if sel.symbol `is` Final =>
          sel.symbol.denot.info match {
            case ExprType(ConstantType(c)) =>
              Some(tpd.Literal(c))
            case ConstantType(c) =>
              Some(tpd.Literal(c))
            case _ => None
          }
        case _ => None
      }
    }

    object ExBooleanLiteral {
      def unapply(tree: tpd.Literal): Option[Boolean] = tree match {
        case Literal(Constant(true)) => Some(true)
        case Literal(Constant(false)) => Some(false)
        case _ => None
      }
    }

    object ExFloatLiteral {
      def unapply(tree: tpd.Literal): Option[Float] = tree match {
        case Literal(c @ Constant(f)) if c.tpe.classSymbol == defn.FloatClass => Some(c.floatValue)
        case _ => None
      }
    }

    object ExDoubleLiteral {
      def unapply(tree: tpd.Literal): Option[Double] = tree match {
        case Literal(c @ Constant(f)) if c.tpe.classSymbol == defn.DoubleClass => Some(c.doubleValue)
        case _ => None
      }
    }

    object ExCharLiteral {
      def unapply(tree: tpd.Literal): Option[Char] = tree match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.CharClass => Some(c.charValue)
        case _ => None
      }
    }

    object ExInt8Literal {
      def unapply(tree: tpd.Literal): Option[Byte] = tree match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.ByteClass => Some(c.byteValue)
        case _ => None
      }
    }

    object ExInt16Literal {
      def unapply(tree: tpd.Literal): Option[Short] = tree match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.ShortClass => Some(c.shortValue)
        case _ => None
      }
    }

    object ExInt32Literal {
      def unapply(tree: tpd.Literal): Option[Int] = tree match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.IntClass => Some(c.intValue)
        case _ => None
      }
    }

    object ExInt64Literal {
      def unapply(tree: tpd.Literal): Option[Long] = tree match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.LongClass => Some(c.longValue)
        case _ => None
      }
    }

    object ExBigIntLiteral {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("scala", "math", "BigInt$", "apply"), Seq(i)) => Some(i)
        case Apply(ExSymbol("stainless", "lang", "package$", "BigInt$", "apply"), Seq(i)) => Some(i)
        case _ => None
      }
    }

    object ExRealLiteral {
      def unapply(tree: tpd.Tree): Option[Seq[tpd.Tree]] = tree match {
        case Apply(ExSymbol("stainless", "lang", "Real$", "apply"), args) => Some(args)
        case _ => None
      }
    }

    object ExUnitLiteral {
      def unapply(tree: tpd.Literal): Boolean = tree match {
        case Literal(c @ Constant(_)) if c.tpe.classSymbol == defn.UnitClass => true
        case _ => false
      }
    }

    /** Returns a string literal from a constant string literal. */
    object ExStringLiteral {
      def unapply(tree: tpd.Tree): Option[String] = tree  match {
        case Literal(c @ Constant(i)) if c.tpe.classSymbol == defn.StringClass =>
          Some(c.stringValue)
        case _ =>
          None
      }
    }

    object ExThisCall {
      def unapply(tree: tpd.Tree): Option[(ThisType, Symbol, Seq[tpd.Tree], Seq[tpd.Tree])] = {
        val optCall = tree match {
          case id @ Ident(_) => Some((id, Nil, Nil))
          case Apply(id @ Ident(_), args) => Some((id, Nil, args))
          case TypeApply(id @ Ident(_), tps) => Some((id, tps, Nil))
          case Apply(TypeApply(id @ Ident(_), tps), args) => Some((id, tps, args))
          case _ => None
        }

        optCall.flatMap { case (id, tps, args) =>
          id.tpe match {
            case ref @ TermRef(tt: ThisType, _) if !(ref.symbol.owner `is` Module) || isMemberObject(ref.symbol.owner) =>
              Some((tt, id.symbol, tps, args))
            case _ => None
          }
        }
      }
    }

    object ExLambda {
      def unapply(tree: tpd.Tree): Option[(Seq[tpd.ValDef], tpd.Tree)] = tree match {
        // In `dd`, `paramss` is a List[List[ValDef] | TypeDef]] to represent:
        //   defName[T1, T2, ...](val x_11, x_12, ..)...(val x_n1, val x_n2, ...)
        // If the DefDef in question has type parameters, then the first element of `paramss`
        // is the list of type parameters, otherwise, `paramss` only contains the ValDefs
        // Here, we are interested in only matching a `dd` of the form:
        //   defName(val x_1, val x_2, ...)
        case Block(Seq(dd @ DefDef(_, paramss@List(tpd.ValDefs(valDefs)), _, _)), ExUnwrapped(Closure(Nil, call, _))) if call.symbol == dd.symbol =>
          Some((valDefs, dd.rhs))
        case _ => None
      }
    }

    /** Matches the construct stainless.math.wrapping[A](a) and returns a */
    object ExWrapping {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree  match {
        case Apply(TypeApply(ExSymbol("stainless", "math", "package$", "wrapping"), Seq(_)), tree :: Nil) =>
          Some(tree)
        case _ =>
          None
      }
    }

    object ExSqrtCall {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "sqrt"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExCeilCall {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "ceil"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExFloorCall {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "floor"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExRintCall {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "rint"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExFPAbsCall {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "abs"), Seq(rhs)) if hasFPType(tree) => Some(rhs)
        case _ => None
      }
    }

    object ExFPMinCall {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "min"), Seq(lhs, rhs)) if hasFPType(tree) => Some((lhs, rhs))
        case _ => None
      }
    }

    object ExFPMaxCall {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(ExSymbol("stainless", "math", "package$", "max"), Seq(lhs, rhs)) if hasFPType(tree) => Some((lhs, rhs))
        case _ => None
      }
    }

    object ExFloatNaN {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case s@ExSymbol("scala", "Float", "NaN") => Some(s)
        case _ => None
      }
    }

    object ExDoubleToLongBits {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Double$", "doubleToLongBits"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExDoubleToRawLongBits {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Double$", "doubleToRawLongBits"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExFloatToIntBits {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Float$", "floatToIntBits"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExFloatToRawIntBits {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Float$", "floatToRawIntBits"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExLongBitsToDouble {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Double$", "longBitsToDouble"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    object ExIntBitsToFloat {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("java", "lang", "Float$", "intBitsToFloat"), Seq(rhs)) => Some(rhs)
        case _ => None
      }
    }

    // Dotc seems slightly less consistent than scalac: it uses to format for
    // casts. Like scalac, it uses Select for `.toByte`, but it also uses
    // Apply("byte2int", arg) for implicit conversions (and perhaps for other
    // conversions as well).
    object ExCastCall {
      // Returns: (arg, from, to)
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, Type, Type)] = tree match {
        case Apply(Ident(name), List(arg)) =>
          val tmp: Option[(Symbol, Symbol)] = name.toString match {
            case "byte2short"   => Some(defn.ByteClass, defn.ShortClass)
            case "byte2int"     => Some(defn.ByteClass, defn.IntClass)
            case "byte2long"    => Some(defn.ByteClass, defn.LongClass)
            case "byte2float"   => Some(defn.ByteClass, defn.FloatClass)
            case "byte2double"  => Some(defn.ByteClass, defn.DoubleClass)

            case "short2byte"   => Some(defn.ShortClass, defn.ByteClass)
            case "short2int"    => Some(defn.ShortClass, defn.IntClass)
            case "short2long"   => Some(defn.ShortClass, defn.LongClass)
            case "short2float"  => Some(defn.ShortClass, defn.FloatClass)
            case "short2double" => Some(defn.ShortClass, defn.DoubleClass)

            case "int2byte"     => Some(defn.IntClass, defn.ByteClass)
            case "int2short"    => Some(defn.IntClass, defn.ShortClass)
            case "int2long"     => Some(defn.IntClass, defn.LongClass)
            case "int2float"    => Some(defn.IntClass, defn.FloatClass)
            case "int2double"   => Some(defn.IntClass, defn.DoubleClass)

            case "long2byte"    => Some(defn.LongClass, defn.ByteClass)
            case "long2short"   => Some(defn.LongClass, defn.ShortClass)
            case "long2int"     => Some(defn.LongClass, defn.IntClass)
            case "long2float"   => Some(defn.LongClass, defn.FloatClass)
            case "long2double"  => Some(defn.LongClass, defn.DoubleClass)

            case "float2double" => Some(defn.FloatClass, defn.DoubleClass)

            case _ => None
          }

          tmp map { case (from, to) => (arg, from.info, to.info) }
        case _ => None
      }
    }

    /** Strips the `Inlined(EmptyTree, Nil, _)` markers with which the inliner wraps the trees that come
      * from the call site of an inlined method (arguments, references to `this`). Unlike
      * `tpd.stripInlined`, this keeps inlined calls that carry bindings.
      */
    def stripInlineMarkers(tree: tpd.Tree): tpd.Tree = tree match {
      case Inlined(_, Nil, expansion) => stripInlineMarkers(expansion)
      case _ => tree
    }

    object ExCall {
      def unapply(tree: tpd.Tree): Option[(Option[tpd.Tree], Symbol, Seq[tpd.Tree], Seq[tpd.Tree])] = {
        val optCall = tree match {
          case tree @ Ident(_) => Some((None, tree.symbol, Nil, Nil))
          case tree @ Select(qualifier, _) => Some((Some(qualifier), tree.symbol, Nil, Nil))
          case tree @ Apply(id: tpd.Ident, args) => Some((None, id.symbol, Nil, args))
          case tree @ Apply(select @ Select(qualifier, _), args) => Some((Some(qualifier), select.symbol, Nil, args))
          case tree @ TypeApply(id: tpd.Ident, tps) => Some((None, id.symbol, tps, Nil))
          case tree @ TypeApply(select @ Select(qualifier, _), tps) => Some((Some(qualifier), select.symbol, tps, Nil))
          case tree @ Apply(ExThisCall(tt, sym, tps, args), newArgs) => Some((Some(tpd.This(tt.cls)), sym, tps, args ++ newArgs))
          case tree @ Apply(ExCall(caller, sym, tps, args), newArgs) => Some((caller, sym, tps, args ++ newArgs))
          case tree @ TypeApply(ExCall(caller, sym, tps, args), newTps) => Some((caller, sym, tps ++ newTps, args))
          case _ => None
        }

        optCall.map { case (rec, sym, tps, args) =>
          // Receivers coming from the call site of an inlined method are wrapped in `Inlined` markers
          val newRec = rec.filterNot { r =>
            val recSym = stripInlineMarkers(r).symbol
            (recSym `is` Module) && !(recSym `is` Case) && !isMemberObject(recSym)
          }
          (newRec, sym, tps, args)
        }
      }
    }

    object ExClassConstruction {
      /** Unnests a series of Apply nodes into a function and its arguments.
        *
        * The arguments are returned in the order they were applied, and all arguments are in one
        * flattened list.
        *
        * @param tree The tree to unnest, typically an application chain (possibly nested Apply nodes).
        * @param allArgs The list of arguments accumulated so far (should be Nil for initial call).
        * @return A tuple containing the function tree and the flattened list of all arguments.
        */
      @tailrec def unnestApply(tree: tpd.Tree, allArgs: List[tpd.Tree]): (tpd.Tree, List[tpd.Tree]) = tree match {
          case Apply(fn, args) => unnestApply(fn, args ++ allArgs)
          case Block(Nil, expr) => unnestApply(expr, allArgs)
          case _ => (tree, allArgs)
      }
      // Here we need the unnest apply to properly handle multiple argument lists.
      // By the fragment checker, we know that at most one of these argument lists will be non empty
      // after filtering out the ignored parameters (e.g., ClassTag).
      def unapply(tree: tpd.Tree): Option[(Type, Seq[tpd.Tree])] =  tree match {
        case Apply(_, _) =>
          val (fun, args) = unnestApply(tree, Nil)
          (fun, args.filter(arg => !isIgnoredParameterType(arg.tpe))) match {
            case (Select(New(tpt), nme.CONSTRUCTOR), args) =>
              Some((tpt.tpe, args))

            case (TypeApply(Select(New(tpt), nme.CONSTRUCTOR), _), args) =>
              Some((tree.tpe, args))

            case (e, args) if (
              (e.symbol.owner `is` Module) &&
              (e.symbol `is` Synthetic) &&
              (e.symbol.name.toString == "apply")
            ) => Some((tree.tpe, args))
            case _ =>
              None
          }

        case Select(s, _) if (tree.symbol `is` Case) && (tree.symbol `is` Module) =>
          Some((tree.tpe, Seq()))

        case Ident(_) if (tree.symbol `is` Case) && (tree.symbol `is` Module) =>
          Some((tree.tpe, Seq()))

        case _ =>
          None
      }
    }

    object ExTuple {
      def unapply(tree: tpd.Tree): Option[Seq[tpd.Tree]] = tree match {
        case Apply(Select(New(tupleType), nme.CONSTRUCTOR), args) if isTuple(tupleType.symbol, args.size) =>
          Some(args)
        case Apply(TypeApply(Select(ExIdentifier(sym, id), _), _), args) if isTuple(sym, args.size) =>
          Some(args)
        case Apply(TypeApply(Select(
          Apply(TypeApply(ExSymbol("scala", "Predef$", "ArrowAssoc"), Seq(_)), Seq(from)),
          ExNamed("->") | ExNamed("$minus$greater")
        ), Seq(_)), Seq(to)) => Some(Seq(from, to))
        // Since Scala 3.10, `->` is an extension method defined directly in `Predef`
        // (`ArrowAssoc` is deprecated). It is an inline method, so calls from source
        // files are inlined (and handled by the `Inlined` case of the extraction),
        // but calls from Tasty units (e.g. from the Stainless library) are not.
        case Apply(TypeApply(Apply(TypeApply(
          ExSymbol("scala", "Predef$", "->" | "$minus$greater"), Seq(_)), Seq(from)
        ), Seq(_)), Seq(to)) => Some(Seq(from, to))
        case _ => None
      }
    }

    object ExTupleExtract {
      private val Pattern = """_(\d{1,2})""".r

      def unapply(tree: tpd.Tree): Option[(tpd.Tree, Int)] = tree match {
        case Select(tuple @ TupleSymbol(i), ExNamed(Pattern(n))) if n.toInt <= i =>
          Some((tuple, n.toInt))
        case _ => None
      }
    }

    object ExUnwrapped {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(
            ExSymbol("scala", "Predef$", "Ensuring") |
            ExSymbol("stainless", "lang", "StaticChecks$", "Ensuring"),
            Seq(arg)) => Some(arg)

        case Apply(ExSymbol("stainless", "lang", "package$", "WrappedFloat"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "WrappedDouble"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "Throwing"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "BooleanDecorations"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "SpecsDecorations"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "StringDecorations"), Seq(arg)) => Some(arg)
        case Apply(ExSymbol("stainless", "lang", "package$", "WhileDecorations"), Seq(arg)) => Some(arg)
        case _ => Some(tree)
      }
    }

    object ExBigIntPattern {
      def unapply(tree: tpd.UnApply): Option[tpd.Literal] = tree match {
        case UnApply(ExSymbol("stainless", "lang", "package$", "BigInt$", "unapply"), _, Seq(l: tpd.Literal)) =>
          Some(l)
        case _ =>
          None
      }
    }

    object ExArrayLiteral {
      def unapply(tree: tpd.Apply): Option[(Type, Seq[tpd.Tree])] = tree match {
        // Array of primitives
        case Apply(ExSymbol("scala", "Array$", "apply"), List(arg, Typed(SeqLiteral(args, _), _))) =>
          tree.tpe match {
            case AppliedType(_, List(t1)) =>
              Some((t1, arg :: args))
            case _ =>
              None
          }

        // Array of objects, which have an extra implicit ClassTag argument (that we do not need)
        case Apply(Apply(TypeApply(ExSymbol("scala", "Array$", "apply"), List(tpt)), List(Typed(SeqLiteral(args, _), _))), ctags) =>
          Some((tpt.tpe, args))

        case Apply(TypeApply(ExSymbol("scala", "Array$", "empty"), List(tpt)), ctags) =>
          Some((tpt.tpe, Nil))

        case _ =>
          None
      }
    }

    object ExNot {
      def unapply(tree: tpd.Select): Option[tpd.Tree] = tree match {
        case Select(t, nme.UNARY_!) if hasBooleanType(t) => Some(t)
        case _ => None
      }
    }

    object ExEquals {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(lhs, nme.EQ), List(rhs)) => Some((lhs,rhs))
        case _ => None
      }
    }

    object ExNotEquals {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(lhs, nme.NE), List(rhs)) => Some((lhs, rhs))
        case _ => None
      }
    }

    object ExUMinus {
      def unapply(tree: tpd.Select): Option[tpd.Tree] = tree match {
        case Select(t, nme.UNARY_-) if hasNumericType(t) => Some(t)
        case _ => None
      }
    }

    object ExBVNot {
      def unapply(tree: tpd.Select): Option[tpd.Tree] = tree match {
        case Select(t, nme.UNARY_~) if hasBVType(t) => Some(t)
        case _ => None
      }
    }

    object ExSkolemTerm {
      def unapply(tree: tpd.Ident): Option[Name] = tree match {
        case Ident(name) if name.toString == "???"=>
          tree.tpe match {
            case s: SkolemType => Some(s.repr)
            case _ => None
          }
        case _ => None
      }
    }

  }

  object StructuralExtractors {
    /** The unsigned types of `stainless.math.Unsigned`, with their size. They are opaque aliases of the signed
      * types of the same size, which must not be dealiased: Stainless maps them to unsigned bitvector types.
      */
    object FrontendUnsignedType {
      def unapply(tpe: Type): Option[Int] = tpe.stripTypeVar match {
        case tr: TypeRef => unsignedTypeSyms.get(tr.symbol)
        case _ => None
      }

      def unapply(tr: tpd.Tree): Option[Int] = unapply(tr.tpe)
    }

    object ExObjectDef {
      def unapply(td: tpd.TypeDef): Boolean = {
        val sym = td.symbol
        td.isClassDef && ((sym `is` ModuleClass) || (sym `is` Package)) && !(sym `is` Case)
      }
    }

    /**
      * Matches `object` (but not `case object`) that have at least one (non-trivial) parent.
      * Such objects are extracted into a normal xt.Class.
      */
    object ExFancyObjectDef {
      def unapply(td: tpd.TypeDef): Boolean = td match {
        case ExObjectDef() =>
          val template: Template[Type] = td.rhs.asInstanceOf[tpd.Template]
          template.parents.exists(p => !isIgnored(p.tpe))
        case _ => false
      }
    }

    /**
      * Matches `object` (but not `case object`) that have no (non-trivial) parents.
      * We are only interested in extracting their content. The object itself is ignored.
      */
    object ExPlainObjectDef {
      def unapply(td: tpd.TypeDef): Boolean = td match {
        case ExFancyObjectDef() => false
        case ExObjectDef() => true
        case _ => false
      }
    }

    /**
      * Matches `ValDefs` that instantiate `objects` that have at least one non-trivial parent.
      * It is translated into a xt.FunDef to create an instance of that object.
      */
    object ExFancyObjectCreation {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type)] = {
        val sym = vd.symbol
        if ((sym `is` Module) && !(sym `is` Case)) {
          sym.denot.info match {
            case TypeRef(_, cls: ClassSymbol) if cls.classDenot.classInfo.declaredParents.exists(p => !isIgnored(p)) =>
              Some((sym, vd.tpt.tpe))
            case _ => None
          }
        } else {
          None
        }
      }
    }

    /**
      * Matches `ValDefs` that instantiate `objects` that have no (non-trivial) parent.
      * Since the object itself is unusued (as we are only interested in its content, not the "shell"),
      * this `ValDef` is ignored as well.
      */
    object ExPlainObjectCreation {
      def unapply(vd: tpd.ValDef): Boolean = vd match {
        case ExFancyObjectCreation(_, _) => false
        case _ => vd.symbol `is` Module
      }
    }

    object ExCaseObject {
      def unapply(s: tpd.Select): Option[Symbol] = {
        if (s.tpe.typeSymbol `is` ModuleClass) {
          Some(s.tpe.typeSymbol)
        } else {
          None
        }
      }
    }

    object ExClassDef {
      def unapply(td: tpd.TypeDef): Boolean = td match {
        case ExObjectDef() => false
        case _ => td.isClassDef
      }
    }

    object ExTypeDef {
      def unapply(td: tpd.TypeDef): Boolean = {
        !td.isClassDef
      }
    }

    object ExFunctionDef {
      def unapply(tree: tpd.DefDef): Option[(Symbol, Seq[tpd.TypeDef], Seq[tpd.ValDef], Type, tpd.Tree)] = tree match {
        case dd @ DefDef(name, _, tpt, rhs) if ((
          name != nme.CONSTRUCTOR &&
          !dd.symbol.is(Accessor) &&
          !dd.symbol.is(Synthetic) &&
          !dd.symbol.is(Label)
        ) || (
          (dd.symbol `is` Synthetic) &&
          canExtractSynthetic(dd.symbol) &&
          !(getAnnotations(tpt.symbol) exists (_._1 == "ignore"))
        )) =>
          Some((dd.symbol, allTypeParams(dd), dd.termParamss.flatten, tpt.tpe, dd.rhs))

        case _ => None
      }

      // Get all type parameters of a DefDef. Note that dd.leadingTypeParams will only retrieve the leading ones
      // which is insufficient for parametric extension methods since these have type parameters in the "middle" of `paramss`.
      // For instance, for the following extension method:
      //   extension[T](m: Option[T])
      //     def map[U](f: U => T): Option[U] = ...
      // `paramss` will be as follows:
      //   List(
      //     List(TypeDef(T)),
      //     List(ValDef(m)),
      //     List(TypeDef(U)),
      //     List(ValDef(f)),
      //   )
      // and `d.leadingTypeParams` will only get `T` and miss `U`.
      private def allTypeParams(dd: tpd.DefDef): Seq[tpd.TypeDef] = {
        def go(paramss: List[tpd.ParamClause], acc: List[tpd.TypeDef]): List[tpd.TypeDef] = {
          paramss match {
            case Nil => acc
            case (tparams@(tparam: tpd.TypeDef) :: _) :: rest => go(rest, acc ++ tparams.asInstanceOf[List[tpd.TypeDef]])
            case _ :: rest => go(rest, acc)
          }
        }
        go(dd.paramss, Nil)
      }
    }

    /**
      * Matches `ValDefs` that represent parameterless variants in a Scala 3 enum.
      * For example, Dotty roughly translates the following snippet:
      * {{{
      *   enum Color {
      *     case Red, Green, Blue
      *   }
      * }}}
      * into:
      * {{{
      *   class Color$ { // i.e. the companion object of Color
      *     val Red: Color = ...
      *     val Green: Color = ...
      *     val Blue: Color = ...
      *     ...
      *   }
      *   ...
      * }}}
      * The extractor will match all three `ValDefs` `Red`, `Green` and `Blue`
      *
      * For enums with at least one variant with data, the story is more or less the same:
      * {{{
      *   enum Option[+T] {
      *     case Some(x: T) extends Option[T]
      *     case None extends Option[Nothing]
      *   }
      * }}}
      * Dotty transforms this snippet to:
      * {{{
      *   class Option$ {
      *     val None: Option[Nothing] = ...
      *     case class Some[T](x: T) extends Option[T] {
      *       ...
      *     }
      *     ...
      *   }
      *   ...
      * }}}
      * Here, the extractor will only match the `None` `ValDef`.
      */
    object ExSimpleEnumValue {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if sym `isAllOf` EnumCase =>
            Some((sym, tpt.tpe))

          case _ => None
        }
      }
    }

    /**
      * Matches a definition of a strict and immutable field that is part of the constructor parameters.
      */
    object ExCtorFieldDef {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type, tpd.Tree)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if
            ((sym `is` CaseAccessor) || (sym `is` ParamAccessor)) &&
            !(sym `is` Synthetic) && !(sym `is` Mutable) // Note: Check for not being lazy omitted because a ctor field cannot be lazy
            => Some((sym, tpt.tpe, vd.rhs))

          case _ => None
        }
      }
    }

    /**
      * Matches a definition of a strict and mutable field that is part of the constructor parameters.
      */
    object ExCtorMutableFieldDef {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type, tpd.Tree)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if
            ((sym `is` CaseAccessor) || (sym `is` ParamAccessor)) &&
            !(sym `is` Synthetic) && (sym `is` Mutable)
            => Some((sym, tpt.tpe, vd.rhs))

          case _ => None
        }
      }
    }

    /**
      * Matches a definition of a strict and immutable field that is not part of the constructor parameters.
      */
    object ExNonCtorFieldDef {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type, tpd.Tree)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if
            !(sym `is` CaseAccessor) && !(sym `is` ParamAccessor) &&
            !(sym `is` Mutable) && !(sym `is` Lazy)
            => Some((sym, tpt.tpe, vd.rhs))

          case _ => None
        }
      }
    }

    /**
      * Matches a definition of a strict and mutable field that is not part of the constructor parameters.
      */
    object ExNonCtorMutableFieldDef {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type, tpd.Tree)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if
            !(sym `is` CaseAccessor) && !(sym `is` ParamAccessor) &&
            // Since a lazy can't be mutable (and vice-versa), we do not need to check the Mutable flag.
            !(sym `is` Synthetic) && (sym `is` Mutable)
            => Some((sym, tpt.tpe, vd.rhs))

          case _ => None
        }
      }
    }

    /**
      * Matches a definition of a lazy field
      */
    object ExLazyFieldDef {
      def unapply(vd: tpd.ValDef): Option[(Symbol, Type, tpd.Tree)] = {
        val sym = vd.symbol
        vd match {
          case ValDef(_, tpt, _) if
            !(sym `is` CaseAccessor) && !(sym `is` ParamAccessor) &&
            !(sym `is` Synthetic) && (sym `is` Lazy)
            => Some((sym, tpt.tpe, vd.rhs))
          case _ => None
        }
      }
    }

    /**
      * Matches against a simple `dd` that may have type parameter and has at most one ValDef clause.
      * That is, `dd` is of the form:
      *     ddName[T1, T2, ...](val x_1, val x_2, ...)
      *          (may be empty)    (may be empty)
      * and not of the general form:
      *     ddName[T1, T2, ...](val x_11, val x_12, ...)(val x_21, val x_22, ...)(...)
      */
    object ExDefDefSimple {
      def unapply(dd: tpd.DefDef): Option[(TermName, List[tpd.TypeDef], List[tpd.ValDef], Tree[Type], tpd.Tree)] = dd match {
        case dd@DefDef(name, _, tpt, _) if dd.termParamss.size <= 1 => // At most one ValDef clause
          Some((name, dd.leadingTypeParams, dd.termParamss.flatten, tpt, dd.rhs))
        case _ => None
      }
    }

    /**
      * Matches the setter function of a non-ctor field.
      */
    object ExFieldSetterFunction {
      def unapply(dd: tpd.DefDef): Option[(Symbol, Symbol, Type, tpd.ValDef, tpd.Tree)] = dd match {
        case ExDefDefSimple(name, _, List(param), tpt, _) if (
          name.isSetterName &&
          (dd.symbol `is` Accessor) && !(dd.symbol `is` Lazy)
        ) =>
          val fieldSymbol = dd.symbol.underlyingSymbol
          val isCtorField = (fieldSymbol `is` ParamAccessor) || (fieldSymbol `is` CaseAccessor)
          val rhs =
            if (isCtorField && dd.rhs.isEmpty) {
              val cls = fieldSymbol.owner.asClass
              val fieldSel = tpd.Select(tpd.This(cls), fieldSymbol.name)
              val paramIdent = tpd.Ident(param.symbol.termRef)
              tpd.Assign(fieldSel, paramIdent)
            }
            else dd.rhs
          Some((dd.symbol, fieldSymbol, tpt.tpe, param, rhs))
        case _ => None
      }
    }

    object ExFunctionOf {
      // This is more or less what `defn.FunctionOf` used to be in 3.3.3, especially the `AppliedType` case.
      // This case concerns parameterized type alias for function types (e.g. type F[A] = A => Int)
      // In 3.3.3, `defn.FunctionOf` would return Some((List(A), Int)) but in 3.5, it would return Some(Nil, Int),
      // omitting the argument list. We therefore "revert" to the 3.3.3 implementation here.
      def unapply(ft: Type)(using DottyContext): Option[(List[Type], Type)] = {
        ft match {
          case defn.PolyFunctionOf(mt: MethodType) =>
            Some(mt.paramInfos, mt.resType)
          case AppliedType(_, _) if defn.isFunctionNType(ft) =>
            val targs = ft.dealias.argInfos
            if (targs.isEmpty) None
            else Some((targs.init, targs.last))
          case _ =>
            None
        }
      }
    }

    object ExAssign {
      def unapply(tree: tpd.Assign): Option[(Symbol, tpd.Tree, tpd.Tree)] = tree match {
        case Assign(sel@Select(lhs, _), rhs) => Some((sel.symbol, lhs, rhs))
        case _ => None
      }
    }

    object ExWhile {
      object WithInvariant {
        def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
          case Apply(
            Select(
              Apply(while2invariant, List(rest)),
              invariantSym),
            List(invariant)) if invariantSym.toString == "invariant" => Some((invariant, rest))
          case _ => None
        }
      }

      object WithWeakInvariant {
        def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
          case Apply(
            Select(
              Apply(while2invariant, List(rest)),
              invariantSym),
            List(invariant)) if invariantSym.toString == "noReturnInvariant" => Some((invariant, rest))
          case _ => None
        }
      }

      object WithInline {
        def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
          case Select(
              Apply(_, List(rest)),
              inlineSym
            ) if inlineSym.toString == "inline" => Some(rest)
          case _ => None
        }
      }

      object WithOpaque {
        def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
          case Select(
              Apply(_, List(rest)),
              opaqueSym
            ) if opaqueSym.toString == "opaque" => Some(rest)
          case _ => None
        }
      }

      def parseWhile(tree: tpd.Tree, optInv: Option[tpd.Tree], optWeakInv: Option[tpd.Tree], inline: Boolean, opaque: Boolean):
        Option[(tpd.Tree, tpd.Tree, Option[tpd.Tree], Option[tpd.Tree], Boolean, Boolean)] = {

        tree match {
          case WithOpaque(rest) => parseWhile(rest, optInv, optWeakInv, inline, true)
          case WithInline(rest) => parseWhile(rest, optInv, optWeakInv, true, opaque)
          case WithInvariant(invariant, rest) => parseWhile(rest, Some(invariant), optWeakInv, inline, opaque)
          case WithWeakInvariant(invariant, rest) => parseWhile(rest, optInv, Some(invariant), inline, opaque)
          case WhileDo(cond, body) => Some((cond, body, optInv, optWeakInv, inline, opaque))
          case _ => None
        }
      }

      // returns condition, body, optional invariant and weak invariant, inline boolean, opaque boolean
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree, Option[tpd.Tree], Option[tpd.Tree], Boolean, Boolean)] =
        parseWhile(tree, None, None, false, false)
    }

    /** Extracts the 'require' contract from an expression (only if it's the
      * first call in the block). */
    object ExRequiredExpression {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, Boolean)] = tree match {
        // An optional message may comes after `body`, but we do not make use of it.
        case Apply(ExSymbol("scala", "Predef$", "require"), body +: _) =>
          Some((body, false))

        // Ditto
        case Apply(ExSymbol("stainless", "lang", "StaticChecks$", "require"), body +: _) =>
          Some((body, true))

        case _ => None
      }
    }
    /** Extracts the 'reads' contract from an expression */
    object ExReadsExpression {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "lang", "package$", "reads"), objs :: Nil) =>
          Some(objs)
        case _ => None
      }
    }

    /** Extracts the 'modifies' contract from an expression */
    object ExModifiesExpression {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "lang", "package$", "modifies"), objs :: Nil) =>
          Some(objs)
        case _ => None
      }
    }

    object ExDecreasesExpression {
      def unapply(tree: tpd.Apply): Option[Seq[tpd.Tree]] = tree match {
        case Apply(ExSymbol("stainless", "lang", "package$", "decreases"), args) => Some(args)
        case _ => None
      }
    }

    /** Matches `requireWitness(call)` and returns `call` */
    object ExRequireWitnessExpression {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "requireWitness"), _), List(call)) => Some(call)
        case Apply(ExSymbol("stainless", "lang", "package$", "requireWitness"), List(call)) => Some(call)
        case _ => None
      }
    }

    object ExAssertExpression {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, Option[String], Boolean)] = tree match {
        // Inlined assert call, due to Scala assert being an inline function.
        case Inlined(
          Ident(ExNamed("Predef$")) | Apply(Ident(ExNamed("assert")), _),
          Nil,
          If(
            Select(body, nme.UNARY_!),
            Apply(ExSymbol("scala", "runtime", "Scala3RunTime$", "assertFailed"), args),
            Literal(Constant(()))
          )
        ) =>
          args.map(stripInlineMarkers) match {
            case List(Literal(cnst: Constant)) => Some((body, Some(cnst.stringValue), false))
            case _ => Some((body, None, false))
          }

        // This case can happen if we have an assert(expr) where expr can be reduced to false at compile-time.
        // The condition takes the position of the assertion, which its verification condition reports.
        case Inlined(
          Ident(ExNamed("Predef$")) | Apply(Ident(ExNamed("assert")), _),
          Nil,
          Apply(ExSymbol("scala", "runtime", "Scala3RunTime$", "assertFailed"), args)
        ) =>
          val cond = tpd.Literal(Constant(false)).withSpan(tree.span)
          args.map(stripInlineMarkers) match {
            case List(Literal(cnst: Constant)) => Some((cond, Some(cnst.stringValue), false))
            case _ => Some((cond, None, false))
          }

        // Scala 3 does not inline the calls to Scala's assert in the body of an inline method.
        case Apply(ExSymbol("scala", "Predef$", "assert"), Seq(body)) =>
          Some((body, None, false))

        case Apply(ExSymbol("stainless", "lang", "StaticChecks$", "assert"), Seq(body)) =>
          Some((body, None, true))

        case Apply(ExSymbol("scala", "Predef$", "assert"), Seq(body, Literal(cnst: Constant))) =>
          Some((body, Some(cnst.stringValue), false))

        case Apply(ExSymbol("stainless", "lang", "StaticChecks$", "assert"), Seq(body, Literal(cnst: Constant))) =>
          Some((body, Some(cnst.stringValue), true))

        case _ => None
      }
    }

    object ExEnsuredExpression {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree, Boolean)] = tree match {
        // An optional message may comes after `contract`, but we do not make use of it.
        case ExCall(Some(rec),
          ExSymbol("scala", "Predef$", "Ensuring", "ensuring"),
          _, contract +: _
        ) => Some((rec, contract, false))

        // Ditto
        case ExCall(Some(rec),
          ExSymbol("stainless", "lang", "StaticChecks$", "Ensuring", "ensuring"),
          _, contract +: _
        ) => Some((rec, contract, true))

        case _ => None
      }
    }

    object ExThrowingExpression {
      def unapply(tree: tpd.Tree): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case ExCall(Some(rec),
          ExSymbol("stainless", "lang", "package$", "Throwing", "throwing"),
          _, Seq(contract)
        ) => Some((rec, contract))
        case _ => None
      }
    }

    /** Matches the `holds` expression at the end of any boolean expression, and returns the boolean expression.*/
    object ExHoldsExpression {
      def unapply(tree: tpd.Select) : Option[tpd.Tree] = tree match {
        case Select(
          Apply(ExSymbol("stainless", "lang", "package$", "BooleanDecorations"), realExpr :: Nil),
          ExNamed("holds")
        ) => Some(realExpr)
        case _ => None
      }
    }

    /** Matches the `holds` expression at the end of any boolean expression with a proof as argument, and returns both of themn.*/
    object ExHoldsWithProofExpression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(Apply(ExSymbol("stainless", "lang", "package$", "BooleanDecorations"), body :: Nil), ExNamed("holds")), proof :: Nil) =>
          Some((body, proof))
        case _ => None
      }
    }

    /** Matches the `because` method at the end of any boolean expression, and return the assertion and the cause. If no "because" method, still returns the expression */
    object ExMaybeBecauseExpressionWrapper {
      def unapply(tree: tpd.Tree) : Some[tpd.Tree] = tree match {
        case Apply(ExSymbol("stainless", "lang", "package$", "because"), body :: Nil) =>
          unapply(body)
        case body => Some(body)
      }
    }

    /** Matches the `because` method at the end of any boolean expression, and return the assertion and the cause.*/
    object ExBecauseExpression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(
          Apply(ExSymbol("stainless", "proof" | "equations", "package$", "boolean2ProofOps"), body :: Nil),
          ExNamed("because")
        ), proof :: Nil) => Some((body, proof))
        case _ => None
      }
    }

    /** Extracts the `(input, output) passes { case In => Out ...}` and returns (input, output, list of case classes) */
    object ExPasses {
      import ExpressionExtractors._

      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree, List[tpd.CaseDef])] = tree match {
        case ExCall(Some(rec),
          ExSymbol("stainless", "lang", "package$", "Passes", "passes"),
          _,
          Seq(ExLambda(_, Match(_, cases)))
        ) =>
          def extract(t: tpd.Tree): Option[tpd.Tree] = t match {
            case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "Passes"), _), Seq(body)) =>
              Some(body)
            case _ => None
          }

          extract(rec) flatMap {
            case ExTuple(Seq(in, out)) => Some((in, out, cases))
            case res => None
          }

        case _ => None
      }
    }

    /** Matches the `bigLength` expression at the end of any string expression, and returns the expression.*/
    object ExBigLengthExpression {
      def unapply(tree: tpd.Apply) : Option[tpd.Tree] = tree match {
        case Apply(Select(
          Apply(ExSymbol("stainless", "lang", "package$", "StringDecorations"), stringExpr :: Nil),
          ExNamed("bigLength")), Nil)
          => Some(stringExpr)
        case _ => None
      }
    }

    /** Matches the `bigSubstring` method at the end of any string expression, and returns the expression and the start index expression.*/
    object ExBigSubstringExpression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(
          Apply(ExSelected("stainless", "lang", "package$", "StringDecorations"), stringExpr :: Nil),
          ExNamed("bigSubstring")), startExpr :: Nil)
          => Some(stringExpr, startExpr)
        case _ => None
      }
    }

    /** Matches the `bigSubstring` expression at the end of any string expression, and returns the expression, the start and end index expressions.*/
    object ExBigSubstring2Expression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(
          Apply(ExSelected("stainless", "lang", "package$", "StringDecorations"), stringExpr :: Nil),
          ExNamed("bigSubstring")), startExpr :: endExpr :: Nil)
          => Some(stringExpr, startExpr, endExpr)
        case _ => None
      }
    }

    object ExErrorExpression {
      def unapply(tree: tpd.Apply) : Option[(String, tpd.Tree)] = tree match {
        case a @ Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "error"), List(tpe)), List(lit : tpd.Literal)) =>
          Some((lit.const.stringValue, tpe))
        case _ =>
          None
      }
    }

    object ExOldExpression {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "old"), Seq(_)), Seq(arg)) => Some(arg)
        case _ => None
      }
    }

    object ExSameAsExpression {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "sameAs"), Seq(_)), Seq(arg)) => Some(arg)
        case _ => None
      }
    }


    object ExSnapshotExpression {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "snapshot"), Seq(_)), Seq(arg)) => Some(arg)
        case _ => None
      }
    }

    object ExFreshCopyExpression {
      def unapply(tree: tpd.Apply) : Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "freshCopy"), List(_)), List(arg)) =>
          Some(arg)
        case _ =>
          None
      }
    }

    /** Matches the implicit conversions `int2bigInt(a)` and `long2bigInt(a)`, and returns `a`. */
    object ExIntToBigInt {
      def unapply(tree: tpd.Tree): Option[tpd.Tree] = tree match {
        case Apply(ExSymbol("scala", "math", "BigInt$", "int2bigInt" | "long2bigInt"), List(t)) => Some(t)
        case _ => None
      }
    }

    /** `MinValue` and `MaxValue` of the unsigned types: `(size, isMax)`. */
    object ExUnsignedMinMax {
      def unapply(tree: tpd.Tree): Option[(Int, Boolean)] = tree match {
        case _: (tpd.Ident | tpd.Select) if unsignedCompanionSyms.contains(tree.symbol.owner) =>
          tree.symbol.name.toString match {
            case "MinValue" => Some((unsignedCompanionSyms(tree.symbol.owner), false))
            case "MaxValue" => Some((unsignedCompanionSyms(tree.symbol.owner), true))
            case _ => None
          }
        case _ => None
      }
    }

    /** A call to an extension method of `stainless.math.Unsigned`: an operation on an unsigned type (defined in
      * its companion object), or a conversion from a signed type to an unsigned type: `(method, receiver, args)`.
      */
    object ExUnsignedExtensionCall {
      def unapply(tree: tpd.Tree): Option[(Symbol, tpd.Tree, Seq[tpd.Tree])] = tree match {
        case ExCall(None, sym, Nil, receiver +: args)
          if (sym `is` ExtensionMethod) && (unsignedCompanionSyms.contains(sym.owner) || sym.owner == unsignedModuleClass) =>
          Some((sym, receiver, args))
        case _ => None
      }
    }

    object ExChooseExpression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "choose"), List(tpt)), Seq(pred)) =>
          Some((tpt, pred))
        case _ => None
      }
    }

    object ExSwapExpression {
      def unapply(tree: tpd.Apply) : Option[(tpd.Tree, tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        case Apply(
          TypeApply(ExSymbol("stainless", "lang", "package$", "swap"), _),
          array1 :: index1 :: array2 :: index2 :: Nil) =>
          Some((array1, index1, array2, index2))
        case _ => None
      }
    }

    object ExCellSwapExpression {
      def unapply(
          tree: tpd.Apply
      ): Option[(tpd.Tree, tpd.Tree)] =
        tree match {
          case Apply(
                TypeApply(
                  ExSymbol("stainless", "lang", "package$", "swap"),
                  _
                ),
                cell1 :: cell2 :: Nil
              ) =>
            Some((cell1, cell2))
          case _ => None
        }
    }

    object ExForallExpression {
      def unapply(tree: tpd.Apply) : Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "forall"), _), List(fun)) =>
          Some(fun)
        case _ => None
      }
    }

    object ExMutableMapWithDefault {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "MutableMap$", "withDefaultValue"), List(tptFrom, tptTo)), List(default)) =>
          Some(tptFrom, tptTo, default)
        case _ => None
      }
    }

    object ExFiniteMap {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree, List[tpd.Tree])] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "Map$", "apply"), List(tptFrom, tptTo)), args) =>
          Some((tptFrom, tptTo, args))
        case _ => None
      }
    }

    object ExFiniteSet {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree,List[tpd.Tree])] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "Set$", "apply"), List(tpt)), args) =>
          Some(tpt, args)
        case _ => None
      }
    }

    object ExFiniteBag {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, List[tpd.Tree])] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "Bag$", "apply"), List(tpt)), args) =>
          Some(tpt, args)
        case _ => None
      }
    }

    private object ExArraySelect {
      def unapply(tree: tpd.Select): Option[(tpd.Tree, String)] = tree match {
        case Select(array, select) if isArrayClassSym(array.tpe.typeSymbol) => Some((array, select.toString))
        case _ => None
      }
    }

    object ExArrayUpdate {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        // This implicit conversion to ArrayOps is shadowed. We therefore skip it here.
        case Apply(ExArraySelect(array, "update"), Seq(index, newValue)) => Some((array, index, newValue))
        case _ => None
      }
    }

    object ExArrayApply {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
        // This implicit conversion to ArrayOps is shadowed. We therefore skip it here.
        case Apply(ExArraySelect(array, "apply"), Seq(index)) => Some((array, index))
        case _ => None
      }
    }

    object ExArrayFill {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Apply(Apply(TypeApply(ExSymbol("scala", "Array$", "fill"), List(baseType)), List(length)), List(dflt)), _) =>
          Some((baseType, length, dflt))

        case _ => None
      }
    }

    object ExArrayUpdated {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Apply(
          TypeApply(Select(Apply(ExSymbol("scala", "Predef$", s), List(lhs)), ExNamed("updated")), _),
          List(index, value)), List(Apply(_, _))) if s.toString `contains` "Array" =>
          Some((lhs, index, value))

        case Apply(
          Select(
            Apply(
              TypeApply(ExSymbol("stainless", "lang", "package$", "ArrayUpdating"), tpe :: Nil),
              array :: Nil
            ),
            ExNamed("updated")
          ), index :: value :: Nil) =>
          Some((array, index, value))

        case _ => None
      }
    }

    /**
     * Extract both Array.length and Array.size as they are equivalent.
     *
     * Note that Array.size is provided thought implicit conversion to
     * scala.collection.mutable.ArrayOps via scala.Predef.*ArrayOps.
     * As such, `arrayOps` can be `intArrayOps`, `genericArrayOps`, etc...
     */
    object ExArrayLength {
      def unapply(tree: tpd.Select): Option[tpd.Tree] = tree match {
        case Select(Apply(ExSymbol("scala", "Predef$", s), List(lhs)), ExNamed("size")) if s.toString.contains("Array") =>
          Some(lhs)

        case ExArraySelect(array, "length") => Some(array)

        case _ => None
      }
    }

    /** Matches the construct List[tpe](a, b, ...) and returns tpe and arguments */
    object ExListLiteral {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, List[tpd.Tree])] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "collection", "List$", "apply"), List(tpt)), args) =>
          Some((tpt, args))
        case _ =>
          None
      }
    }

    /** Matches the construct covcollection.List[tpe](a, b, ...) and returns tpe and arguments */
    object ExCovListLiteral {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, List[tpd.Tree])] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "covcollection", "List$", "apply"), List(tpt)), args) =>
          Some((tpt, args))
        case _ =>
          None
      }
    }

    /** Matches the construct scala.List[tpe](a, b, ...) and returns tpe and arguments */
    object ExScalaListLiteral {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, List[tpd.Tree])] = tree match {
        case Apply(TypeApply(fun @ Select(qual, _), List(tpt)), args)
        if fun.symbol.name == nme.apply &&
           libraryModels.get(qual.tpe.widen.classSymbol).contains(covListSymbol.companionModule.moduleClass) =>
          Some((tpt, args))
        case _ =>
          None
      }
    }

    /** Matches an implication `lhs ==> rhs` and returns (lhs, rhs)*/
    object ExImplies {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(
          lhs@ExSymbol("stainless", "lang", "package$", "BooleanDecorations"),
          ExNamed("==>") | ExNamed("$eq$eq$greater")), List(rhs)) =>
          Some((lhs, rhs))
        case _ =>
          None
      }
    }

    /** Matches `lhs &&& rhs` and returns (lhs, rhs)*/
    object ExSplitAnd {
      def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
        case Apply(Select(
          lhs@ExSymbol("stainless", "lang", "package$", "BooleanDecorations"),
          ExNamed("&&&") | ExNamed("$amp$amp$amp")), List(rhs)) =>
          Some((lhs, rhs))
        case _ =>
          None
      }
    }

    object ExGhost {
      def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
        case Apply(TypeApply(ExSymbol("stainless", "lang", "package$", "ghost"), _), List(body)) =>
          Some(body)
        case _ =>
          None
      }
    }

    object ExIndexedAt {
      def unapply(annot: Annotation): Option[tpd.Tree] = annot match {
        case ConcreteAnnotation(
          Apply(Select(New(ExSymbol("stainless", "annotation", "indexedAt")), _), List(arg))
        ) => Some(arg)
        case _ => None
      }
    }

    object ExQualified {
      def unapply(annot: Annotation): Option[tpd.Tree] = annot.symbol match {
        case ExSymbol("scala", "annotation", "qualified") => Some(annot.tree)
        case _ => None
      }
    }
  }

  object ExAndThen {
    def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
      case Apply(TypeApply(sel@Select(lhs, _), _), List(rhs)) =>
        sel match {
          case ExSymbol("scala", "Function1", "andThen") => Some((lhs, rhs))
          case _ => None
        }
      case _ =>
        None
    }
  }

  object ExCompose {
    def unapply(tree: tpd.Apply): Option[(tpd.Tree, tpd.Tree)] = tree match {
      case Apply(TypeApply(sel@Select(lhs, _), _), List(rhs)) =>
        sel match {
          case ExSymbol("scala", "Function1", "compose") => Some((lhs, rhs))
          case _ => None
        }
      case _ =>
        None
    }
  }

  object ExIdentity {
    def unapply(tree: tpd.Apply): Option[tpd.Tree] = tree match {
      case Apply(TypeApply(ExSymbol("scala", "Predef$", "identity"), Seq(_)), Seq(body)) =>
        Some(body)
      case Apply(TypeApply(ExSymbol("scala", "Predef$", "locally"), Seq(_)), Seq(body)) =>
        Some(body)
      case _ => None
    }
  }
}
