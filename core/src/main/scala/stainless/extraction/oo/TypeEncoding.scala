/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package oo

import inox.collections.*


class TypeEncoding(override val s: Trees, override val t: Trees)
                  (using override val context: inox.Context)
  extends ExtractionPipeline
     with SimpleSorts
     with oo.CachingPhase
     with utils.SyntheticSorts { self =>

  import t._
  import t.dsl._

  /** A choice of a value of `res` that satisfies `pred` (Inox's DSL has no chooses). */
  private def choose(res: t.ValDef)(pred: t.Variable => t.Expr): t.Expr =
    t.Choose(res, pred(res.toVariable)).copiedFrom(res)

  override type FunctionResult = Seq[t.FunDef]
  protected def registerFunctions(symbols: t.Symbols, functions: Seq[FunctionResult]): t.Symbols =
    symbols.withFunctions(functions.flatten)

  /* ====================================
   *             IDENTIFIERS
   * ==================================== */

  private class CachedID[T](builder: T => Identifier)
    extends utils.ConcurrentCached[T, Identifier](builder)

  private val refID = FreshIdentifier("Object")
  private def ref = T(refID)()

  private val (int,  intValue)  = (FreshIdentifier("Integer"),   FreshIdentifier("value"))
  private val (bool, boolValue) = (FreshIdentifier("Boolean"),   FreshIdentifier("value"))
  private val (char, charValue) = (FreshIdentifier("Character"), FreshIdentifier("value"))
  private val (real, realValue) = (FreshIdentifier("Real"),      FreshIdentifier("value"))
  private val (str,  strValue)  = (FreshIdentifier("String"),    FreshIdentifier("value"))
  private val (open, openValue) = (FreshIdentifier("Open"),      FreshIdentifier("value"))
  private val (arr,  arrValue)  = (FreshIdentifier("Array"),     FreshIdentifier("value"))
  private val (set,  setValue)  = (FreshIdentifier("Set"),       FreshIdentifier("value"))
  private val (bag,  bagValue)  = (FreshIdentifier("Bag"),       FreshIdentifier("value"))
  private val (map,  mapValue)  = (FreshIdentifier("Map"),       FreshIdentifier("value"))
  private val unit = FreshIdentifier("Unit")

  private val bv: ((Boolean, Int)) => Identifier = new CachedID[(Boolean, Int)]({
    case (signed, i) => FreshIdentifier((if (signed) "Signed" else "Unsigned") + "Bitvector" + i)
  })
  private val bvValue: ((Boolean, Int)) => Identifier =
    new CachedID[(Boolean, Int)](_ => FreshIdentifier("value"))

  private val fp: ((Int, Int)) => Identifier = new CachedID[(Int, Int)]({
    case (exponent, significand) => FreshIdentifier("FloatE" + exponent + "S" + significand)
  })
  private val fpValue: ((Int, Int)) => Identifier =
    new CachedID[(Int, Int)](_ => FreshIdentifier("value"))

  private val tpl: Int => Identifier = new CachedID[Int](i => FreshIdentifier("Tuple" + i))
  private val tplValue: Int => Identifier = new CachedID[Int](i => FreshIdentifier("value"))

  private val fun: Int => Identifier = new CachedID[Int](i => FreshIdentifier("Function" + i))
  private val funValue: Int => Identifier = new CachedID[Int](_ => FreshIdentifier("value"))

  private val adt: Identifier => Identifier = new CachedID[Identifier](_.freshen)
  private val adtValue: Identifier => Identifier = new CachedID[Identifier](_ => FreshIdentifier("value"))

  // The sorts of class hierarchies (see `TransformerContext.hierarchyOf`), by the root of the hierarchy, and the
  // constructors of `Object` that box their values
  private val hierarchyID = new CachedID[Identifier](_.freshen)
  private val hierarchyBox = new CachedID[Identifier](_.freshen)
  private val hierarchyValue = new CachedID[Identifier](_ => FreshIdentifier("value"))
  private def hierarchy(root: Identifier, tps: Seq[t.Type] = Seq()) = T(hierarchyID(root))(tps*)

  // Boxing of the values of type parameters that are not encoded, see `wrap` and `unwrap`
  private val boxID = FreshIdentifier("box")
  private val unboxID = FreshIdentifier("unbox")

  // First-order type codes, see `typeCode`
  private val codeID = FreshIdentifier("Type")
  private val isOfID = FreshIdentifier("isOf")
  private def code = T(codeID)()
  private val canonTypeParam: Int => s.TypeParameter =
    new utils.ConcurrentCached[Int, s.TypeParameter](i => s.TypeParameter(FreshIdentifier("T" + i), Seq()))
  private val canonVar: Int => Identifier = new CachedID[Int](i => FreshIdentifier("v" + i))


  /* ====================================
   *          OBJECT TESTING
   * ==================================== */

  private def isObject(tpe: s.Type)(using scope: Scope): Boolean = tpe match {
    case ct: s.ClassType => scope.context.hierarchyOf(ct.id).isEmpty
    case s.NothingType() | s.AnyType() => true
    case s.UnknownType(_) => true
    case s.TypeBounds(_, _, _) => true
    case tp: s.TypeParameter => scope.tparams contains tp
    case ta: s.TypeApply => ta.isAbstract(using scope.symbols)
    case _ => false
  }

  private def isSimple(tpe: s.Type)(using Scope): Boolean = !s.typeOps.exists(isObject)(tpe)

  /** The root of the hierarchy whose sort encodes the values of `tpe`, if any. */
  private def hierarchyOf(tpe: s.Type)(using scope: Scope): Option[Identifier] = tpe match {
    case ct: s.ClassType => scope.context.hierarchyOf(ct.id)
    case s.RefinementType(vd, _) => hierarchyOf(vd.tpe)
    case ta: s.TypeApply if !ta.isAbstract(using scope.symbols) => hierarchyOf(ta.resolve(using scope.symbols))
    case _ => None
  }

  /** The root of the hierarchy whose sort encodes the values of `tpe`, when that sort keeps the type parameters
   *  of its root (see `TransformerContext.isParametric`). */
  private def parametricHierarchyOf(tpe: s.Type)(using scope: Scope): Option[Identifier] =
    hierarchyOf(tpe).filter(scope.context.isParametric)

  /** The type arguments of `tpe`, a type of a class of a parametric hierarchy, which are those of its root. */
  private def classArgs(tpe: s.Type)(using scope: Scope): Seq[s.Type] = tpe match {
    case s.ClassType(_, tps) => tps
    case s.RefinementType(vd, _) => classArgs(vd.tpe)
    case ta: s.TypeApply if !ta.isAbstract(using scope.symbols) => classArgs(ta.resolve(using scope.symbols))
    case _ => throw inox.FatalError(s"Unexpected type of a parametric hierarchy: $tpe")
  }

  /** The type arguments of the sort of a parametric hierarchy for the class type arguments `tps`. They have no
   *  refinements, so that the same values have the same types whatever the type tests of their arguments. */
  private def hierarchyArgs(tps: Seq[s.Type])(using scope: Scope): Seq[t.Type] =
    tps.map(tp => stripRefinements(scope.transform(tp)))

  /** The type of the values of hierarchy `root` that are instances of class type arguments `tps`. */
  private def hierarchyType(root: Identifier, tps: Seq[s.Type])(using scope: Scope): t.Type =
    if (scope.context.isParametric(root)) hierarchy(root, hierarchyArgs(tps)) else hierarchy(root)

  /** The type arguments of the sort of hierarchy `root` for the values of type `tpe`. */
  private def sortArgs(root: Identifier, tpe: s.Type)(using scope: Scope): Seq[t.Type] =
    if (scope.context.isParametric(root)) hierarchyArgs(classArgs(tpe)) else Seq()

  /** The type arguments of the erased view of a parametric hierarchy, whose values are those that `Object` boxes. */
  private def anyArgs(tps: Seq[s.Type]): Seq[s.Type] = tps.map(tp => s.AnyType().copiedFrom(tp))

  /** The type arguments of the sort of hierarchy `root` for its values that `Object` boxes. */
  private def boxedArgs(root: Identifier)(using context: TransformerContext): Seq[t.Type] =
    if (context.isParametric(root)) context.symbols.getClass(root).typeArgs.map(_ => ref) else Seq()


  private def simplify(lambda: t.Lambda): t.Expr = lambda match {
    case t.Lambda(Seq(vd), t.Application(f: t.Variable, Seq(v: t.Variable))) if vd.toVariable == v => f
    case _ => lambda
  }

  /* The subclasses of open classes that the program doesn't know (see `methods.Sealing`) are unknown objects:
   * `Open` in `Object`, and `Ext` in the sort of a hierarchy. The same unknown object may extend several open
   * classes, even of different hierarchies, as it tells by a field for each placeholder (the subclasses that
   * `Sealing` adds, flagged `IsPlaceholder`) whether it is one of its members, which it keeps when it moves
   * from a sort to another. (An uninterpreted membership function of its number would do, but Inox would then
   * see the type tests that call it quantify, see `inox.ast.Definitions.ensureStratifiedInvariant`.) */
  private val hierarchyExt = new CachedID[Identifier](id => FreshIdentifier(id.name + "Ext"))
  private val hierarchyExtValue = new CachedID[Identifier](_ => FreshIdentifier("id"))
  private val hierarchyInvID = new CachedID[Identifier](id => FreshIdentifier(id.name + "Inv"))
  private val hierarchyKnownID = new CachedID[Identifier](id => FreshIdentifier("is" + id.name + "Known"))
  // The membership field of placeholder `_2` in the unknown objects of the sort of hierarchy `_1` (or `Object`)
  private val memberField = new CachedID[(Identifier, Identifier)](p => FreshIdentifier("is" + p._2.name))

  private def isPlaceholder(id: Identifier)(using symbols: s.Symbols): Boolean =
    symbols.getClass(id).flags contains s.IsPlaceholder

  /** The constructor, number field and type of the unknown objects of hierarchy `root` (at type arguments `tps`
   *  when its sort keeps the type parameters of its root, see `TransformerContext.isParametric`), or of `Object`. */
  private def unknowns(root: Option[Identifier], tps: Seq[t.Type] = Seq()): (Identifier, Identifier, t.Type) = root match {
    case Some(root) => (hierarchyExt(root), hierarchyExtValue(root), hierarchy(root, tps))
    case None => (open, openValue, ref)
  }

  /** The fields of the unknown objects of hierarchy `root`, or of `Object`. */
  private def unknownFields(root: Option[Identifier])(using context: TransformerContext): Seq[t.ValDef] =
    t.ValDef(unknowns(root)._2, t.IntegerType()) +:
      context.placeholders.map(cd => t.ValDef(memberField(root.getOrElse(open) -> cd.id), t.BooleanType()))

  private def selectField(e: t.Expr, tpe: t.Type, id: Identifier): t.Expr = e match {
    case v: t.Variable => t.Annotated(e.getField(id).copiedFrom(e), Seq(DropVCs)).copiedFrom(e)
    case _ => let(("x" :: tpe.copiedFrom(e)).copiedFrom(e), e) { x =>
      t.Annotated(x.getField(id).copiedFrom(e), Seq(DropVCs)).copiedFrom(e)
    }.copiedFrom(e)
  }

  /** The unknown object `e` of the sort of `from` (a hierarchy at type arguments `fromTps`, or `Object`), as one
   *  of the sort of `to` (at type arguments `toTps`). Unknown objects are members of their placeholders at any
   *  type arguments, as their fields don't depend on them. */
  private def moveUnknown(e: t.Expr, from: Option[Identifier], to: Option[Identifier],
                          fromTps: Seq[t.Type] = Seq(), toTps: Seq[t.Type] = Seq())
                         (using context: TransformerContext): t.Expr = {
    val tpe = unknowns(from, fromTps)._3
    let(("x" :: tpe.copiedFrom(e)).copiedFrom(e), e) { x =>
      t.ADT(unknowns(to)._1, toTps, unknownFields(from).map(vd => selectField(x, tpe, vd.id))).copiedFrom(e)
    }
  }

  /** Whether `e`, a value of the sort of placeholder `id`, is an unknown object that is a member of `id`. */
  private def placeholderTest(e: t.Expr, id: Identifier, tps: Seq[t.Type] = Seq())
                             (using context: TransformerContext): t.Expr = {
    val root = context.hierarchyOf(id)
    val (cons, _, tpe) = unknowns(root, tps)
    (e `is` cons).copiedFrom(e) && selectField(e, tpe, memberField(root.getOrElse(open) -> id))
  }

  /** The number of `e`, a member of placeholder `id`, which is its only field `__x`. */
  private def placeholderSelect(e: t.Expr, id: Identifier, field: Identifier, tps: Seq[t.Type] = Seq())
                               (using context: TransformerContext): t.Expr = {
    assert(context.symbols.getClass(id).fields.map(_.id) == Seq(field))
    val (_, number, tpe) = unknowns(context.hierarchyOf(id), tps)
    selectField(e, tpe, number)
  }

  /* ====================================
   *      WRAPPING AND UNWRAPPING
   * ==================================== */

  private def getRefField(e: t.Expr, id: Identifier): t.Expr = e match {
    case v: t.Variable => t.Annotated(e.getField(id).copiedFrom(e), Seq(DropVCs)).copiedFrom(e)
    case _ => let(("x" :: ref.copiedFrom(e)).copiedFrom(e), e) { x =>
      t.Annotated(x.getField(id).copiedFrom(e), Seq(DropVCs)).copiedFrom(e)
    }.copiedFrom(e)
  }

  private def erased[T <: s.Type](tpe: T): T = {
    val s.NAryType(tps, recons) = tpe: @unchecked
    recons(tps.map(tp => s.AnyType().copiedFrom(tp))).copiedFrom(tpe).asInstanceOf[T]
  }

  private def erasedBy(tpe: s.Type)(using scope: Scope): s.Type = s.typeOps.postMap {
    case tp: s.TypeParameter if scope.tparams contains tp => Some(s.AnyType().copiedFrom(tp))
    case tb @ s.TypeBounds(s.NothingType(), s.AnyType(), _) => Some(s.AnyType().copiedFrom(tb))
    case _ => None
  } (tpe)

  private def wrap(e: t.Expr, tpe: s.Type)(using scope: Scope): t.Expr = (tpe match {
    case s.AnyType() => e
    case s.ClassType(id, tps) => scope.context.hierarchyOf(id) match {
      // The values of parametric hierarchies are boxed at their erased view
      case Some(root) if scope.context.isParametric(root) && !sameEncoding(tpe, s.ClassType(root, anyArgs(tps))) =>
        wrap(convert(e, tpe, s.ClassType(root, anyArgs(tps)).copiedFrom(tpe)), s.ClassType(root, anyArgs(tps)).copiedFrom(tpe))
      // Unknown objects keep their number in `Object`
      case Some(root) if scope.context.mayBeUnknown(id) =>
        val args = boxedArgs(root)(using scope.context)
        let(("x" :: hierarchy(root, args)).copiedFrom(e), e) { x =>
          t.IfExpr((x `is` hierarchyExt(root)).copiedFrom(e),
            moveUnknown(x, Some(root), None, args)(using scope.context),
            C(hierarchyBox(root))(x).copiedFrom(e)).copiedFrom(e)
        }
      case Some(root) => C(hierarchyBox(root))(e)
      case None => e
    }
    // Values of the type parameters of sort invariants are boxed into uninterpreted objects, see `Scope.empty`
    case tp: s.TypeParameter if scope.boxed(tp) && !scope.tparams.contains(tp) =>
      t.FunctionInvocation(boxID, Seq(scope.transform(tp)), Seq(e))
    case tp: s.TypeParameter => e
    case s.ADTType(id, tps) => C(adt(id))(convert(e, tpe, erased(tpe)))
    case s.RefinementType(vd, pred) => wrap(e, vd.tpe)
    case (_: s.PiType | _: s.SigmaType) => wrap(e, erased(tpe))
    case s.FunctionType(from, _) => C(fun(from.size))(convert(e, tpe, erased(tpe)))
    case s.TupleType(tps) => C(tpl(tps.size))(convert(e, tpe, erased(tpe)))
    case (_: s.ArrayType) => C(arr)(convert(e, tpe, erased(tpe)))
    case (_: s.SetType) => C(set)(convert(e, tpe, erased(tpe)))
    case (_: s.BagType) => C(bag)(convert(e, tpe, erased(tpe)))
    case (_: s.MapType) => C(map)(convert(e, tpe, erased(tpe)))
    case s.BVType(signed, size) => C(bv(signed -> size))(e)
    case s.FPType(exponent, significand) => C(fp(exponent -> significand))(e)
    case s.IntegerType() => C(int)(e)
    case s.BooleanType() => C(bool)(e)
    case s.CharType() => C(char)(e)
    case s.RealType() => C(real)(e)
    case s.StringType() => C(str)(e)
    case s.UnitType() => let(("u" :: t.UnitType()).copiedFrom(e), e) { _ => t.ADT(unit, Seq(), Seq()).copiedFrom(e) }
  }).copiedFrom(e)

  /* ====================================
   *            TYPE CODES
   * ==================================== */

  /* Type parameters that are encoded (see `Scope.empty`) are passed as first-order type codes: values of
   * the synthetic sort `Type`, whose meaning is given by `isOf(x: Object, c: Type): Boolean`. This is a
   * defunctionalization of the type predicates `Object => Boolean`: each type that is passed as a type
   * argument gets a constructor of `Type`, whose fields are the codes of the type parameters and the values
   * of the variables that occur in it, and `isOf` interprets it with `instanceOf`.
   *
   * Type codes are not functions, so Inox has no lambdas to unroll against them.
   */

  /** A type up to the renaming of its type parameters and variables, to `T0`, `T1`, ... and `v0`, `v1`, ...
   *  in the order in which they occur.
   */
  private case class CodeKey(tpe: s.Type, typeParams: Int, vars: Seq[s.Variable])

  // The constructors of `Type`, which are the same across runs since cached functions refer to them
  private val codeCons: CodeKey => Identifier = new CachedID[CodeKey]({ key =>
    val name = key.tpe match {
      case s.ClassType(id, _) => id.name
      case s.ADTType(id, _) => id.name
      case _ => key.tpe.getClass.getSimpleName.stripSuffix("Type")
    }
    FreshIdentifier(name + "Type")
  })
  private val codeKeys = ConcurrentLookupMap.empty[Identifier, CodeKey]
  private val codeField: ((Identifier, Int)) => Identifier = new CachedID[(Identifier, Int)]({ case (_, i) =>
    FreshIdentifier("arg" + i)
  })

  /** The types `tpes` up to the renaming of their type parameters and free variables (see `CodeKey`): the
   *  renamed types, the type parameters and free variables in the order in which they occur, and their renamings.
   */
  private def canonical(tpes: Seq[s.Type]): (Seq[s.Type], Seq[s.TypeParameter], Seq[s.Variable], Seq[s.Variable]) = {
    val tps = scala.collection.mutable.ListBuffer.empty[s.TypeParameter]
    val vars = scala.collection.mutable.ListBuffer.empty[s.Variable]
    object collector extends s.ConcreteOOSelfTreeTraverser {
      override def traverse(tpe: s.Type): Unit = tpe match {
        case tp: s.TypeParameter => if (!tps.contains(tp)) tps += tp
        case _ => super.traverse(tpe)
      }
      override def traverse(e: s.Expr): Unit = e match {
        case v: s.Variable => if (!vars.contains(v)) vars += v; super.traverse(e)
        case _ => super.traverse(e)
      }
    }
    tpes.foreach(collector.traverse)
    val free = tpes.flatMap(s.typeOps.variablesOf).toOrderedSet
    val fvs = vars.filter(free).toSeq

    val tpSubst: Map[s.TypeParameter, s.Type] = tps.zipWithIndex.map { case (tp, i) => tp -> canonTypeParam(i) }.toOrderedMap
    val varSubst: Map[s.Variable, s.Variable] = fvs.zipWithIndex.map { case (v, i) =>
      v -> s.Variable(canonVar(i), s.typeOps.instantiateType(v.tpe, tpSubst), Seq())
    }.toOrderedMap
    (tpes.map(tpe => s.typeOps.replaceFromSymbols(varSubst, s.typeOps.instantiateType(tpe, tpSubst))),
      tps.toSeq, fvs, fvs.map(varSubst))
  }

  /** The code of type `tpe`, whose free type parameters are tested by codes in `scope`. */
  private def typeCode(tpe: s.Type)(using scope: Scope): t.Expr = tpe match {
    case tp: s.TypeParameter if scope.testers.contains(tp) => scope.testers(tp)
    // Type parameters that aren't encoded aren't tested (see `typeArgCode`)
    case tp: s.TypeParameter => anyCode
    case _ =>
      val (Seq(canon), tps, fvs, vars) = canonical(Seq(tpe)): @unchecked
      val key = CodeKey(canon, tps.size, vars)
      val id = codeCons(key)
      codeKeys.putIfAbsent(id, key)

      t.ADT(id, Seq(), tps.map(tp => typeCode(tp)) ++ fvs.map(v => scope.transform(v))).copiedFrom(tpe)
  }

  /** The code of `Any`, which any object satisfies. */
  private def anyCode(using scope: Scope): t.Expr = typeCode(s.AnyType())

  private def stripRefinements(tpe: t.Type): t.Type = t.typeOps.preMap {
    case t.RefinementType(vd, _) => Some(stripRefinements(vd.tpe))
    case _ => None
  } (tpe)

  // The parameters of `isOf`
  private val isOfX = FreshIdentifier("x")
  private val isOfC = FreshIdentifier("c")

  /** The constructor of the code `id`, and the case of `isOf` that interprets it. */
  private def codeDefinition(id: Identifier)(using context: TransformerContext): (t.ADTConstructor, t.MatchCase) = {
    val CodeKey(tpe, nTps, vars) = codeKeys(id)
    val tpVds = (0 until nTps).map(i => t.ValDef(FreshIdentifier("T" + i), code))
    val scope = context.emptyScope.testing((0 until nTps).map(canonTypeParam) zip tpVds.map(_.toVariable))
    // The variables keep their identifiers, so that the test refers to the binders of the case
    val varVds = vars.map(v => t.ValDef(v.id, stripRefinements(scope.transform(v.tpe))))
    val varMap = varVds.map(vd => vd.id -> vd.toVariable).toOrderedMap
    val test = t.exprOps.postMap {
      case v: t.Variable if varMap.contains(v.id) => Some(varMap(v.id))
      case _ => None
    } (instanceOf(t.Variable(isOfX, ref, Seq()), s.AnyType(), tpe)(using scope))

    val vds = tpVds ++ varVds
    val cons = new t.ADTConstructor(id, codeID, vds.zipWithIndex.map { case (vd, i) => t.ValDef(codeField(id -> i), vd.tpe) })
    val cse = t.MatchCase(t.ADTPattern(None, id, Seq(), vds.map(vd => t.WildcardPattern(Some(vd)))), None, test)
    (cons, cse)
  }

  /** The sort of the codes that `funs` and `sorts` use, and `isOf`. */
  private def codeDefinitions(funs: Iterable[t.FunDef], sorts: Iterable[t.ADTSort])
                             (using context: TransformerContext): (t.ADTSort, t.FunDef) = {
    def codesIn(traverse: t.ConcreteStainlessSelfTreeTraverser => Unit): Set[Identifier] = {
      var res = OrderedSet.empty[Identifier]
      val traverser = new t.ConcreteStainlessSelfTreeTraverser {
        override def traverse(e: t.Expr): Unit = e match {
          case t.ADT(id, _, _) if codeKeys.contains(id) => res += id; super.traverse(e)
          case _ => super.traverse(e)
        }
      }
      traverse(traverser)
      res
    }

    // `Any` always has a code, so that `Type` has a constructor
    val anyID = anyCode(using context.emptyScope) match { case t.ADT(id, _, _) => id case _ => sys.error("unreachable") }
    var todo = OrderedSet(anyID) ++ funs.flatMap(fd => codesIn(_.traverse(fd))) ++ sorts.flatMap(sort => codesIn(_.traverse(sort)))
    var definitions = OrderedMap.empty[Identifier, (t.ADTConstructor, t.MatchCase)]
    while (todo.nonEmpty) {
      val id = todo.head
      val definition = codeDefinition(id)
      definitions += id -> definition
      todo = todo.tail ++ (codesIn(_.traverse(definition._2.rhs)) -- definitions.keySet)
    }

    // By name and type rather than by identifier, since the codes are created in the order in which
    // functions are encoded, which depends on the order of the transformation of the program
    val sorted = definitions.toSeq.sortBy { case (id, _) => (id.name, codeKeys.get(id).fold("null")(_.toString), id.globalId) }.map(_._2)
    val sort = new t.ADTSort(codeID, Seq(), sorted.map(_._1), Seq(t.Synthetic))
    val c = t.ValDef(isOfC, code)
    val isOf = new t.FunDef(isOfID, Seq(), Seq(t.ValDef(isOfX, ref), c), t.BooleanType(),
      t.MatchExpr(c.toVariable, sorted.map(_._2)), Seq(t.Synthetic, t.DropVCs))
    (sort, isOf)
  }

  /** Whether `e` is an instance of the encoded type parameter `tp`, whose code is `c`. */
  private def isOfCode(e: t.Expr, tp: s.Type, c: t.Expr)(using scope: Scope): t.Expr = {
    val test = t.FunctionInvocation(isOfID, Seq(), Seq(e, c)).copiedFrom(e)
    tp match {
      case tp: s.TypeParameter =>
        val s.TypeBounds(lo, hi, _) = tp.bounds: @unchecked
        val selfBounded = (s.typeOps.typeParamsOf(lo) ++ s.typeOps.typeParamsOf(hi)).contains(tp)
        if (selfBounded) test else {
          val upper = if (hi == s.AnyType()) test else t.and(test, instanceOf(e, s.AnyType(), hi)).copiedFrom(e)
          if (lo == s.NothingType()) upper else t.or(instanceOf(e, s.AnyType(), lo), upper).copiedFrom(e)
        }
      case _ => test
    }
  }

  /** The code passed for the type argument `tp` of a function whose type parameter is encoded.
   *
   *  The type parameters of sort invariants are not encoded (see `Scope.empty`): their values are boxed
   *  (see `wrap`), and any object may be such a box.
   */
  private def typeArgCode(tp: s.Type)(using scope: Scope): t.Expr = tp match {
    case tp: s.TypeParameter if scope.boxed(tp) && !scope.tparams.contains(tp) && !scope.testers.contains(tp) =>
      anyCode
    case _ => typeCode(tp)
  }

  private def unwrap(e: t.Expr, tpe: s.Type)(using scope: Scope): t.Expr = (tpe match {
    case s.AnyType() => e
    case s.ClassType(id, tps) => scope.context.hierarchyOf(id) match {
      // The values of parametric hierarchies are boxed at their erased view
      case Some(root) if scope.context.isParametric(root) && !sameEncoding(s.ClassType(root, anyArgs(tps)), tpe) =>
        val erasedView = s.ClassType(root, anyArgs(tps)).copiedFrom(tpe)
        convert(unwrap(e, erasedView), erasedView, tpe)
      case Some(root) if scope.context.mayBeUnknown(id) =>
        let(("x" :: ref).copiedFrom(e), e) { x =>
          t.IfExpr((x `is` open).copiedFrom(e),
            moveUnknown(x, None, Some(root), Seq(), boxedArgs(root)(using scope.context))(using scope.context),
            getRefField(x, hierarchyValue(root))).copiedFrom(e)
        }
      case Some(root) => getRefField(e, hierarchyValue(root))
      case None => e
    }
    case tp: s.TypeParameter if scope.boxed(tp) && !scope.tparams.contains(tp) =>
      t.FunctionInvocation(unboxID, Seq(scope.transform(tp)), Seq(e))
    case tp: s.TypeParameter => e
    case s.ADTType(id, tps) => convert(getRefField(e, adtValue(id)), erased(tpe), tpe)
    case s.RefinementType(vd, pred) => unwrap(e, vd.tpe)
    case (_: s.PiType | _: s.SigmaType) => unwrap(e, erased(tpe))
    case s.FunctionType(from, _) => convert(getRefField(e, funValue(from.size)), erased(tpe), tpe)
    case s.TupleType(tps) => convert(getRefField(e, tplValue(tps.size)), erased(tpe), tpe)
    case (_: s.ArrayType) => convert(getRefField(e, arrValue), erased(tpe), tpe)
    case (_: s.SetType) => convert(getRefField(e, setValue), erased(tpe), tpe)
    case (_: s.BagType) => convert(getRefField(e, bagValue), erased(tpe), tpe)
    case (_: s.MapType) => convert(getRefField(e, mapValue), erased(tpe), tpe)
    case s.BVType(signed, size) => getRefField(e, bvValue(signed -> size))
    case s.FPType(exponent, significand) => getRefField(e, fpValue(exponent, significand))
    case s.IntegerType() => getRefField(e, intValue)
    case s.BooleanType() => getRefField(e, boolValue)
    case s.CharType() => getRefField(e, charValue)
    case s.RealType() => getRefField(e, realValue)
    case s.StringType() => getRefField(e, strValue)
    case s.UnitType() => let(("u" :: ref.copiedFrom(e)).copiedFrom(e), e) { _ => t.UnitLiteral().copiedFrom(e) }
  }).copiedFrom(e)


  /* ====================================
   *          TYPE CONVERSIONS
   * ==================================== */

  private val convertID = new CachedID[Identifier](id => FreshIdentifier("as" + id.name))

  /** Whether values of types `tpe` and `expected` have the same encoding, so that [[convert]] leaves them unchanged. */
  private def sameEncoding(tpe: s.Type, expected: s.Type)(using scope: Scope): Boolean = {
    val t1 = tpe.getType(using scope.symbols)
    val t2 = expected.getType(using scope.symbols)
    erasedBy(t1) == erasedBy(t2) || isObject(t1) && isObject(t2) || (hierarchyOf(t1) match {
      // The values of parametric hierarchies have the same encoding when their sorts have the same arguments
      case Some(root) if scope.context.isParametric(root) =>
        hierarchyOf(t2) == Some(root) && hierarchyArgs(classArgs(t1)) == hierarchyArgs(classArgs(t2))
      case Some(root) => hierarchyOf(t2) == Some(root)
      case None => false
    })
  }

  private def convert(e: t.Expr, tpe: s.Type, expected: s.Type)(using scope: Scope): t.Expr = {
    val t1 = tpe.getType(using scope.symbols)
    val t2 = expected.getType(using scope.symbols)

    ((e, t1, t2) match {
      case _ if sameEncoding(t1, t2) => e

      // An unreachability assertion keeps its own description, such as that of a `throw`
      case (t.Assert(cond, err, t.NoTree(_)), s.NothingType(), t2) if !isObject(t2) =>
        t.Assert(cond, err, t.NoTree(scope.transform(t2)).copiedFrom(e)).copiedFrom(e)

      case (e, s.NothingType(), t2) if !isObject(t2) =>
        t.Error(scope.transform(t2), e match {
          case t.Error(_, descr) => descr
          case _ => s"Expression of type Nothing: ${e.toString}"
        })

      case (_, t1, t2) if isObject(t1) && !isObject(t2) => unwrap(e, t2)
      case (_, t1, t2) if !isObject(t1) && isObject(t2) => wrap(e, t1)

      case (_, t1, t2) if scope.converters `contains` (t1 -> t2) =>
        t.Application(scope.converters(t1 -> t2), Seq(e))

      case (_, t1, t2) if scope.converters `contains` t2 =>
        t.Application(scope.converters(t2), Seq(wrap(e, t1)))

      case (_, s.RefinementType(vd, pred), t2) =>
        convert(e, vd.tpe, t2)

      // The conversions of the type arguments of a parametric hierarchy are inlined in a specialized function,
      // which can't use the conversions that generic sort functions pass (that a converting scope has)
      case (_, t1, t2) if parametricHierarchyOf(t1).isDefined && hierarchyOf(t1) == hierarchyOf(t2) && scope.converters.isEmpty =>
        hierarchyConversion(e, hierarchyOf(t1).get, classArgs(t1), classArgs(t2))

      case (_, s.ADTType(id1, tps1), s.ADTType(id2, tps2)) if id1 == id2 && scope.converters.isEmpty && scope.context.isRegular(id1) =>
        sortConversion(e, id1, tps1, tps2)

      case (_, s.ADTType(id1, tps1), s.ADTType(id2, tps2)) if id1 == id2 =>
        t.FunctionInvocation(convertID(id1), (tps1 ++ tps2).map(tp => scope.transform(tp)),
          e +: (tps1 zip tps2 flatMap { case (tp1, tp2) => Seq(
            simplify(\(("x" :: scope.transform(tp1)).copiedFrom(tp1))(x => convert(x, tp1, tp2)).copiedFrom(tp1)),
            simplify(\(("x" :: scope.transform(tp2)).copiedFrom(tp2))(x => convert(x, tp2, tp1)).copiedFrom(tp2))
          )}
        ))

      case (t.Lambda(params, body), s.FunctionType(from1, to1), s.FunctionType(from2, to2)) =>
        val newParams = (params zip from2) map { case (vd, tpe) => vd.copy(tpe = scope.transform(tpe)).copiedFrom(vd) }
        val unifiedParams = newParams zip (from1 zip from2) map { case (vd, (tp1, tp2)) => convert(vd.toVariable, tp2, tp1) }
        val newBody = convert(t.exprOps.replaceFromSymbols((params.map(_.toVariable) zip unifiedParams).toOrderedMap, body), to1, to2)
        t.Lambda(newParams, newBody)

      case (_, s.FunctionType(from1, to1), s.FunctionType(from2, to2)) =>
        val newParams = from2.map(tp => t.ValDef.fresh("x", scope.transform(tp), true).copiedFrom(tp))
        val unifiedParams = newParams zip (from1 zip from2) map { case (vd, (tp1, tp2)) => convert(vd.toVariable, tp2, tp1) }
        t.Lambda(newParams, convert(t.Application(e, unifiedParams).copiedFrom(e), to1, to2))

      case (t.Tuple(es), s.TupleType(tps1), s.TupleType(tps2)) =>
        t.Tuple(es zip (tps1 zip tps2) map { case (e, (tp1, tp2)) => convert(e, tp1, tp2) })

      case (_, s.TupleType(tps1), s.TupleType(tps2)) =>
        t.Tuple((tps1 zip tps2).zipWithIndex map {
          case ((tp1, tp2), i) => convert(t.TupleSelect(e, i + 1).copiedFrom(e), tp1, tp2)
        })

      case (t.FiniteArray(elems, _), s.ArrayType(b1), s.ArrayType(b2)) =>
        t.FiniteArray(elems.map(e => convert(e, b1, b2)), scope.transform(b2))

      case (t.LargeArray(elems, dflt, size, base), s.ArrayType(b1), s.ArrayType(b2)) =>
        t.LargeArray(elems.map(p => p._1 -> convert(p._2, b1, b2)),
          convert(dflt, b1, b2), size, scope.transform(b2))

      case (t.ArrayUpdated(a, i, v), s.ArrayType(b1), s.ArrayType(b2)) =>
        t.ArrayUpdated(convert(a, tpe, expected), i, convert(v, b1, b2))

      case (_, s.ArrayType(b1), s.ArrayType(b2)) =>
        choose(t.ValDef(FreshIdentifier("res"), scope.transform(expected), Seq(t.DropVCs)).copiedFrom(e)) {
          res => forall(("i" :: t.Int32Type().copiedFrom(e)).copiedFrom(e)) {
            i => t.Equals(
              convert(t.ArraySelect(e, i).copiedFrom(e), b1, b2),
              t.ArraySelect(res, i).copiedFrom(e)
            ).copiedFrom(e)
          }.copiedFrom(e)
        }

      case (t.FiniteSet(elems, _), s.SetType(b1), s.SetType(b2)) =>
        t.FiniteSet(elems.map(e => convert(e, b1, b2)), scope.transform(b2))

      case (t.SetAdd(set, elem), s.SetType(b1), s.SetType(b2)) =>
        t.SetAdd(convert(set, tpe, expected), convert(elem, b1, b2))

      case (t.SetIntersection(lhs, rhs), s.SetType(b1), s.SetType(b2)) =>
        t.SetIntersection(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (t.SetUnion(lhs, rhs), s.SetType(b1), s.SetType(b2)) =>
        t.SetUnion(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (t.SetDifference(lhs, rhs), s.SetType(b1), s.SetType(b2)) =>
        t.SetDifference(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (_, s.SetType(b1), s.SetType(b2)) =>
        choose(t.ValDef(FreshIdentifier("res"), scope.transform(expected), Seq(t.DropVCs)).copiedFrom(e)) {
          res => forall(("x" :: scope.transform(b1)).copiedFrom(e)) {
            x => t.Equals(
              t.ElementOfSet(x, e).copiedFrom(e),
              t.ElementOfSet(convert(x, b1, b2), res).copiedFrom(e)
            ).copiedFrom(e)
          }.copiedFrom(e)
        }

      case (t.FiniteBag(elems, _), s.BagType(b1), s.BagType(b2)) =>
        t.FiniteBag(elems.map(p => p._1 -> convert(p._2, b1, b2)), scope.transform(b2))

      case (t.BagAdd(bag, elem), s.BagType(b1), s.BagType(b2)) =>
        t.BagAdd(convert(bag, tpe, expected), convert(elem, b1, b2))

      case (t.BagIntersection(lhs, rhs), s.BagType(b1), s.BagType(b2)) =>
        t.BagIntersection(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (t.BagUnion(lhs, rhs), s.BagType(b1), s.BagType(b2)) =>
        t.BagUnion(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (t.BagDifference(lhs, rhs), s.BagType(b1), s.BagType(b2)) =>
        t.BagDifference(convert(lhs, tpe, expected), convert(rhs, tpe, expected))

      case (_, s.BagType(b1), s.BagType(b2)) =>
        choose(t.ValDef(FreshIdentifier("res"), scope.transform(expected), Seq(t.DropVCs)).copiedFrom(e)) {
          res => forall(("x" :: scope.transform(b1)).copiedFrom(e)) {
            x => t.Equals(
              t.MultiplicityInBag(x, e).copiedFrom(e),
              t.MultiplicityInBag(convert(x, b1, b2), res).copiedFrom(e)
            ).copiedFrom(e)
          }.copiedFrom(e)
        }

      case (t.FiniteMap(pairs, dflt, _, _), s.MapType(f1, t1), s.MapType(f2, t2)) =>
        t.FiniteMap(pairs.map(p => convert(p._1, f1, f2) -> convert(p._2, t1, t2)),
          convert(dflt, t1, t2), scope.transform(f2), scope.transform(t2))

      case (t.MapUpdated(m, k, v), s.MapType(f1, t1), s.MapType(f2, t2)) =>
        t.MapUpdated(convert(m, tpe, expected), convert(k, f1, f2), convert(v, t1, t2))

      case (_, s.MapType(f1, t1), s.MapType(f2, t2)) =>
        choose(t.ValDef(FreshIdentifier("res"), scope.transform(expected), Seq(t.DropVCs)).copiedFrom(e)) {
          res => forall(("x" :: scope.transform(f1)).copiedFrom(e)) {
            x => t.Equals(
              convert(t.MapApply(e, x).copiedFrom(e), t1, t2),
              t.MapApply(res, convert(x, f1, f2)).copiedFrom(e)
            ).copiedFrom(e)
          }.copiedFrom(e)
        }

      case _ => t.Choose(
        t.ValDef.fresh("res", scope.transform(expected)).copiedFrom(e),
        t.BooleanLiteral(false).copiedFrom(e)
      )
    }).copiedFrom(e)
  }


  /* ====================================
   *          INSTANCE TESTS
   * ==================================== */

  private val instanceID = new CachedID[Identifier](id => FreshIdentifier("is" + id.name))

  def dealias(tp: s.Type)(using s.Symbols): s.Type = s.typeOps.preMap {
    case ta: s.TypeApply if !ta.isAbstract => Some(ta.resolve)
    case tp => None
  } (tp)

  private def instanceOf(e: t.Expr, in: s.Type, expected: s.Type)(using scope: Scope): t.Expr = {
    // A value is an instance of a wildcard `? <: hi`, such as the type that a pattern `case x: Box[?]` binds,
    // when it is an instance of `hi`: `Box[?]` is then tested as `Box[Any]`, by its constructor only. This
    // doesn't hold of the arguments of functions and the keys of maps, which aren't covariant, so it is done
    // after resolving aliases. Types with binders are left to the cases below, which test their parts.
    def widenBounds(tpe: s.Type): s.Type = tpe match {
      case s.TypeBounds(s.NothingType(), hi, _) => widenBounds(hi)
      case _: s.FunctionType | _: s.PiType | _: s.SigmaType | _: s.RefinementType | _: s.MapType => tpe
      case s.NAryType(tps, recons) => recons(tps.map(widenBounds))
    }
    val tpe = widenBounds(dealias(expected)(using scope.symbols))
    ((dealias(in)(using scope.symbols), tpe) match {
      case (tp1, tp2) if (
        tp1 == tp2 &&
        !s.typeOps.typeParamsOf(tp2).exists { t2 =>
          (scope.testers `contains` t2) ||
          s.typeOps.typeParamsOf(tp1).exists { t1 =>
            scope.testers `contains` (t1 -> t2)
          }
        }
      ) => t.BooleanLiteral(true)

      case (tp1, tp2) if scope.testers `contains` (tp1 -> tp2) =>
        t.Application(scope.testers(tp1 -> tp2), Seq(e))

      case (tp1, tp2) if scope.testers `contains` tp2 =>
        isOfCode(wrap(e, tp1), tp2, scope.testers(tp2))

      case (_, s.AnyType()) => t.BooleanLiteral(true)
      case (_, s.NothingType()) => t.BooleanLiteral(false)

      case (_, s.UnknownType(_)) => t.BooleanLiteral(true)

      case (s.TypeBounds(_, hi, _), _) => instanceOf(e, hi, tpe)
      case (_, s.TypeBounds(_, hi, _)) => instanceOf(e, in, hi)

      case (s.RefinementType(vd, pred), _) => instanceOf(e, vd.tpe, tpe)

      case (_, s.RefinementType(vd, pred)) =>
        instanceOf(e, in, vd.tpe) &&
        t.Let(
          scope.transform(vd),
          convert(e, in, vd.tpe),
          scope.transform(pred, s.BooleanType().copiedFrom(pred))
        ).copiedFrom(e)

      case (_, ct @ s.ClassType(id, tps)) if scope.context.hierarchyOf(id).isDefined =>
        val root = scope.context.hierarchyOf(id).get
        val parametric = scope.context.isParametric(root)
        // The type tests of classes take the values of their sorts at their erased views (see `classInstance`)
        val args = boxedArgs(root)(using scope.context)
        def test(e: t.Expr) = instanceCall(id, e, tps.map(tp => typeCode(tp)))(using scope.context)
        if (isObject(in)) {
          val boxed = (e `is` hierarchyBox(root)).copiedFrom(e) && test(getRefField(e, hierarchyValue(root)))
          if (!scope.context.mayBeUnknown(id)) boxed
          else boxed || ((e `is` open).copiedFrom(e) && test(moveUnknown(e, None, Some(root), Seq(), args)(using scope.context)))
        } else if (hierarchyOf(in) == Some(root) && parametric && sameEncoding(in, ct) &&
                   !tps.flatMap(s.typeOps.typeParamsOf).exists(tp => scope.testers `contains` tp)) {
          // The type arguments of the sort already are those of the class: only its constructors are tested
          val sargs = sortArgs(root, in)
          t.orJoin(constructors(id)(using scope.symbols).map { c =>
            if (isPlaceholder(c)(using scope.symbols)) placeholderTest(e, c, sargs)(using scope.context)
            else t.IsConstructor(e, c).copiedFrom(e)
          })
        } else if (hierarchyOf(in) == Some(root)) {
          if (parametric) test(convert(e, in, s.ClassType(root, anyArgs(tps)).copiedFrom(ct))) else test(e)
        } else hierarchyOf(in) match {
          // An unknown object of another hierarchy may also be one of this hierarchy
          case Some(r) if scope.context.hasUnknowns(r) && scope.context.mayBeUnknown(id) =>
            (e `is` hierarchyExt(r)).copiedFrom(e) &&
              test(moveUnknown(e, Some(r), Some(root), sortArgs(r, in), args)(using scope.context))
          case _ => t.BooleanLiteral(false)
        }

      // A class outside the hierarchy of `in`, such as a marker trait, is tested on the boxed value
      case (_, ct: s.ClassType) if hierarchyOf(in).isDefined =>
        instanceOf(wrap(e, in), s.AnyType().copiedFrom(in), ct)

      case (_, s.ClassType(id, tps)) if isObject(in) =>
        t.FunctionInvocation(
          instanceID(id), Seq(),
          e +: tps.map(tp => typeCode(tp))
        )

      case (s.ADTType(id1, tps1), s.ADTType(id2, tps2)) if id1 == id2 && !scope.testers.hasPairs && scope.context.isRegular(id1) =>
        sortInstanceTest(e, id1, tps1, tps2)

      case (s.ADTType(id1, tps1), s.ADTType(id2, tps2)) if id1 == id2 =>
        t.FunctionInvocation(
          instanceID(id1), tps1 map (tp => scope.transform(tp)),
          e +: (tps1 zip tps2 map { case (tp1, tp2) =>
            simplify(\(("x" :: scope.transform(tp1)).copiedFrom(tp1)) { x =>
              instanceOf(x, tp1, tp2).copiedFrom(tp1)
            })
          })
        )

      case (_, s.ADTType(id, tps)) if isObject(in) =>
        (e `is` adt(id)).copiedFrom(e) &&
        instanceOf(getRefField(e, adtValue(id)), erased(tpe), tpe)

      case (ft1 @ (_: s.FunctionType | _: s.PiType), ft2 @ (_: s.FunctionType | _: s.PiType)) =>
        def extract(tpe: s.Type): (Seq[s.ValDef], s.Type) = tpe match {
          case s.FunctionType(from, to) => (from.map(tp => s.ValDef.fresh("x", tp, true).copiedFrom(tp)), to)
          case s.PiType(params, to) => (params, to)
        }

        val (nparams1, to1) = extract(ft1)
        val (nparams2, to2) = extract(ft2)

        val paramsCond = t.andJoin(nparams1 zip nparams2 map { case (vd1, vd2) =>
          instanceOf(scope.transform(vd2.toVariable), vd2.tpe, vd1.tpe)
        }).copiedFrom(e)

        val app = t.Application(e, nparams1 map (vd => scope.transform(vd.toVariable))).copiedFrom(e)
        val toCond = (nparams1 zip nparams2).foldRight(instanceOf(app, to1, to2)) { case ((vd1, vd2), e) =>
          val nvd1 = scope.transform(vd1)
          if (t.exprOps.variablesOf(e) contains nvd1.toVariable) {
            t.Let(nvd1, convert(scope.transform(vd2.toVariable), vd2.tpe, vd1.tpe), e).copiedFrom(e)
          } else {
            e
          }
        }

        t.Forall(nparams2.map(vd => scope.transform(vd)), t.Implies(paramsCond, toCond).copiedFrom(e))

      case (_, s.FunctionType(from, _)) if isObject(in) =>
        (e `is` fun(from.size)).copiedFrom(e) &&
        instanceOf(getRefField(e, funValue(from.size)), erased(tpe), tpe)

      case (_, s.PiType(params, _)) if isObject(in) =>
        (e `is` fun(params.size)).copiedFrom(e) &&
        instanceOf(getRefField(e, funValue(params.size)), erased(tpe), tpe)

      case (tt1 @ (_: s.TupleType | _: s.SigmaType), tt2 @ (_: s.TupleType | _: s.SigmaType)) =>
        def extract(tpe: s.Type): (Seq[s.ValDef], s.Type) = tpe match {
          case s.TupleType(from :+ to) => (from.map(tp => s.ValDef.fresh("x", tp, true).copiedFrom(tp)), to)
          case s.SigmaType(params, to) => (params, to)
        }

        val (nparams1, to1) = extract(tt1)
        val (nparams2, to2) = extract(tt2)

        val paramsCond = t.andJoin((nparams1 zip nparams2).zipWithIndex map { case ((vd1, vd2), i) =>
          instanceOf(t.TupleSelect(e, i + 1).copiedFrom(e), vd1.tpe, vd2.tpe)
        }).copiedFrom(e)

        val innerCond = instanceOf(t.TupleSelect(e, nparams1.size + 1).copiedFrom(e), to1, to2)

        val wrappedCond1 = nparams1.zipWithIndex.foldRight(innerCond) { case ((vd, i), body) =>
          val nvd = scope.transform(vd)
          if (t.exprOps.variablesOf(body) contains nvd.toVariable) {
            t.Let(nvd, t.TupleSelect(e, i + 1).copiedFrom(e), body).copiedFrom(body)
          } else {
            body
          }
        }

        val toCond = (nparams1 zip nparams2).zipWithIndex.foldRight(wrappedCond1) { case (((vd1, vd2), i), body) =>
          val nvd2 = scope.transform(vd2)
          if (t.exprOps.variablesOf(body) contains nvd2.toVariable) {
            t.Let(nvd2, convert(t.TupleSelect(e, i + 1).copiedFrom(e), vd1.tpe, vd2.tpe), body).copiedFrom(body)
          } else {
            body
          }
        }

        t.and(paramsCond, toCond)

      case (_, s.TupleType(tpes)) if isObject(in) =>
        (e `is` tpl(tpes.size)).copiedFrom(e) &&
        instanceOf(getRefField(e, tplValue(tpes.size)), erased(tpe), tpe)

      case (_, s.SigmaType(params, to)) =>
        (e `is` tpl(params.size + 1)).copiedFrom(e) &&
        instanceOf(getRefField(e, tplValue(params.size + 1)), erased(tpe), tpe)

      case (s.ArrayType(b1), s.ArrayType(b2)) =>
        forall(("i" :: Int32Type().copiedFrom(e)).copiedFrom(e)) { i =>
          ((
            (t.Int32Literal(0).copiedFrom(e) <= i).copiedFrom(e) &&
            (i < t.ArrayLength(e).copiedFrom(e)).copiedFrom(e)
          ) ==> (
            instanceOf(t.ArraySelect(e, i).copiedFrom(e), b1, b2)
          )).copiedFrom(e)
        }.copiedFrom(e)

      case (_, s.ArrayType(_)) if isObject(in) =>
        (e `is` arr).copiedFrom(e) &&
        instanceOf(getRefField(e, arrValue), erased(tpe), tpe)

      case (s.SetType(b1), s.SetType(b2)) =>
        forall(("x" :: scope.transform(b1)).copiedFrom(e)) { x =>
          (t.ElementOfSet(x, e).copiedFrom(e) ==> instanceOf(x, b1, b2)).copiedFrom(e)
        }.copiedFrom(e)

      case (_, s.SetType(_)) if isObject(in) =>
        (e `is` set).copiedFrom(e) &&
        instanceOf(getRefField(e, setValue), erased(tpe), tpe)

      case (s.BagType(b1), s.BagType(b2)) =>
        forall(("x" :: scope.transform(b1)).copiedFrom(e)) { x =>
          ((
            (t.MultiplicityInBag(x, e).copiedFrom(e) > IntegerLiteral(0).copiedFrom(e)).copiedFrom(e)
          ) ==> (
            instanceOf(x, b1, b2)
          )).copiedFrom(e)
        }.copiedFrom(e)

      case (_, s.BagType(_)) if isObject(in) =>
        (e `is` bag).copiedFrom(e) &&
        instanceOf(getRefField(e, bagValue), erased(tpe), tpe)

      case (s.MapType(f1, t1), s.MapType(f2, t2)) =>
        forall(("x" :: scope.transform(f1)).copiedFrom(e)) { x =>
          instanceOf(t.MapApply(e, x).copiedFrom(e), t1, t2)
        }

      case (_, s.MapType(_, _)) if isObject(in) =>
        (e `is` map).copiedFrom(e) &&
        instanceOf(getRefField(e, mapValue), erased(tpe), tpe)

      case (_, s.BVType(signed, size)) if isObject(in) => e `is` bv(signed -> size)
      case (_, s.IntegerType()) if isObject(in) => e `is` int
      case (_, s.BooleanType()) if isObject(in) => e `is` bool
      case (_, s.CharType()) if isObject(in) => e `is` char
      case (_, s.RealType()) if isObject(in) => e `is` real
      case (_, s.StringType()) if isObject(in) => e `is` str
      case (_, s.UnitType()) if isObject(in) => e `is` unit
      case _ => t.BooleanLiteral(false)
    }).copiedFrom(e)
  }


  /* ====================================
   *           CLASS INSTANCE
   * ==================================== */

  private def constructors(cd: s.ClassDef)(using s.Symbols): Seq[Identifier] =
    (cd +: cd.descendants).filterNot(_.flags contains s.IsAbstract).map(_.id)

  private def constructors(id: Identifier)(using symbols: s.Symbols): Seq[Identifier] =
    constructors(symbols.getClass(id))

  // The class instance function depends on the current class as well as its children on
  // which the `instanceOf` call well be recursively performed, so the cache key consists of
  // - the class definition
  // - the children class definitions
  private val classInstanceCache = new ExtractionCache[s.ClassDef, t.FunDef]({
    (cd, context) => ClassKey(cd) + SetKey(cd.children(using context.symbols).toOrderedSet)
  })

  // Whether the field types of a sort are being transformed, whose refinements can't select fields (they
  // aren't checked in a function, see `verification.TypeChecker.wellFormedADT`)
  private val inSortFields = ThreadLocal.withInitial[Boolean](() => false)

  private def inFields[A](in: Boolean)(a: => A): A = {
    val prev = inSortFields.get
    inSortFields.set(in)
    try a finally inSortFields.set(prev)
  }

  private def sortFields[A](a: => A): A = inFields(true)(a)

  // The classes whose type tests are being built, which can't be inlined into themselves
  private val inlining = ThreadLocal.withInitial[Set[Identifier]](() => OrderedSet.empty)

  /** The type test of class `id` on `e`. The tests of the classes of hierarchy sorts without type parameters
   *  are inlined, as the tests of ADT sorts are, which Princess needs to unfold them in time (the tests that
   *  select fields are left as calls in the field types of sorts). */
  private def instanceCall(id: Identifier, e: t.Expr, codes: Seq[t.Expr])
                          (using context: TransformerContext): t.Expr = {
    val call = t.FunctionInvocation(instanceID(id), Seq(), e +: codes).copiedFrom(e)
    if (codes.nonEmpty || context.hierarchyOf(id).isEmpty || inlining.get.contains(id)) call
    else {
      val fd = {
        inlining.set(inlining.get + id)
        try inFields(false)(classInstance(id)) finally inlining.set(inlining.get - id)
      }
      if (inSortFields.get && t.exprOps.exists { case _: t.ADTSelector => true case _ => false }(fd.fullBody)) call
      else e match {
        case v: t.Variable => t.exprOps.replaceFromSymbols(OrderedMap(fd.params.head -> v), fd.fullBody).copiedFrom(e)
        case _ =>
          val vd = fd.params.head.freshen
          t.Let(vd, e, t.exprOps.replaceFromSymbols(OrderedMap(fd.params.head -> vd.toVariable), fd.fullBody)).copiedFrom(e)
      }
    }
  }

  private def classInstance(id: Identifier)(using context: TransformerContext): t.FunDef = {
    import context.symbols
    import symbols.{given, _}
    val cd = symbols.getClass(id)
    classInstanceCache.cached(cd, context) {
      mkFunDef(instanceID(id), t.DropVCs, t.Synthetic)() { _ =>
        (("x" :: context.encodedClass(id)) +: cd.typeArgs.map(_.id.name :: code), BooleanType(), {
          case x +: tps =>
            given scope: Scope = context.emptyScope.testing(cd.typeArgs zip tps)
            if (cd.children.nonEmpty) {
              t.orJoin(
                cd.typed.children.map(ccd => instanceOf(x, cd.typed.toType, ccd.toType))
              )
            } else if (cd.flags contains s.IsPlaceholder) {
              val args = context.hierarchyOf(id).map(boxedArgs).getOrElse(Seq())
              placeholderTest(x, id, args) &&
              t.andJoin(cd.fields.map(vd => instanceOf(placeholderSelect(x, id, vd.id, args), vd.tpe, vd.tpe)))
            } else {
              (x `is` cd.id) &&
              t.andJoin(cd.fields.map(vd => instanceOf(t.ADTSelector(x, vd.id), vd.tpe, vd.tpe)))
            }
        })
      }
    }
  }


  /* ====================================
   *           CLASS UNAPPLY
   * ==================================== */

  private val unapplyID = new CachedID[Identifier](_.freshen)

  // The class unapply function depends on the current class and all its descendants
  // as it directly checks the dominated constructor set (no use of `instanceOf`).
  // The dependencies are therefore
  // - the class definition
  // - the descendant class definitions
  // - the synthetic OptionSort definitions
  private val classUnapplyCache = new ExtractionCache[s.ClassDef, t.FunDef]({ (cd, context) =>
    ClassKey(cd) + SetKey(cd.descendants(using context.symbols).toOrderedSet) + OptionSort.key(using context.symbols)
  })

  private def classUnapply(id: Identifier)(using context: TransformerContext): t.FunDef = {
    import context.symbols
    import symbols.given
    val cd = symbols.getClass(id)
    classUnapplyCache.cached(cd, context) {
      import OptionSort._
      // The unapply functions of the classes of parametric hierarchies have the type parameters of their class
      val parametric = context.hierarchyOf(cd.id).exists(context.isParametric)
      val tparams = if (parametric) cd.typeArgs.map(tp => context.emptyScope.transform(tp)) else Seq()
      val fd = mkFunDef(unapplyID(cd.id), t.DropVCs, t.Synthetic, t.IsUnapply(isEmpty, get))() { _ =>
        val cons = constructors(cd)
        def condition(e: t.Expr): t.Expr = t.orJoin(cons.map { c =>
          if (isPlaceholder(c)) placeholderTest(e, c, tparams) else t.IsConstructor(e, c)
        })

        val scope = if (parametric) context.emptyScope else context.emptyScope.in(cd.id)
        val returnType = t.tupleTypeWrap(cd.fields.map(vd => scope.transform(vd.tpe)))
        val xType = if (parametric) hierarchy(context.hierarchyOf(cd.id).get, tparams) else context.encodedClass(cd.id)
        (Seq("x" :: xType), T(option)(returnType), { case Seq(x) =>
          if_ (condition(x)) {
            val r = t.tupleWrap(cd.fields.map { vd =>
              if (isPlaceholder(cd.id)) placeholderSelect(x, cd.id, vd.id, tparams) else t.ADTSelector(x, vd.id)
            })
            C(some)(returnType)(r)
          } else_ {
            C(none)(returnType)()
          }
        })
      }
      fd.copy(tparams = tparams.map(tp => t.TypeParameterDef(tp.asInstanceOf[t.TypeParameter]))).copiedFrom(fd)
    }
  }


  /* ====================================
   *         UNAPPLY FUNCTION
   * ==================================== */

  // The unapply function only depends on the synthetic OptionSort
  private val unapplyAnyCache = new ExtractionCache[s.Symbols, t.FunDef](
    (_, context) => OptionSort.key(using context.symbols)
  )

  private def unapplyAny(using context: TransformerContext): t.FunDef = unapplyAnyCache.cached(context.symbols, context) {
    import context.symbols.given
    import OptionSort.{value => _, _}
    mkFunDef(FreshIdentifier("InstanceOf"), t.DropVCs, t.Synthetic, t.IsUnapply(isEmpty, get))("A", "B") {
      case Seq(a, b) => (
        Seq("p" :: (a =>: t.BooleanType()), "t" :: (a =>: b), "x" :: a),
        T(option)(b), { case Seq(p, t, x) =>
          if_ (p(x)) {
            C(some)(b)(t(x))
          } else_ {
            C(none)(b)()
          }
        }
      )
    }
  }


  /* ====================================
   *           SORT INSTANCE
   * ==================================== */

  // The sort instance function depends only on the sort definition, so
  // we can use a simple cache here
  private val sortInstanceCache = new SimpleCache[s.ADTSort, t.FunDef]

  private def sortInstance(id: Identifier)(using context: TransformerContext): t.FunDef = {
    import context.{symbols, emptyScope => scope}
    import symbols.given
    val sort = symbols.getSort(id)
    sortInstanceCache.cached(sort, context) {
      val in = sort.typeArgs.map(_.freshen)
      val tin = in.map(tp => scope.transform(tp).asInstanceOf[t.TypeParameter])

      val x = "x" :: T(id)(tin*)
      val fs = tin map { i => i.id.name :: (i =>: t.BooleanType()) }

      val newScope = scope `testing` (in zip fs map { case (ti, vd) => (ti, ti) -> vd.toVariable })
      val fullBody = t.orJoin(sort.typed(in).constructors map { cons =>
        (x.toVariable `is` cons.id) &&
        t.andJoin(cons.fields.map(vd => instanceOf(x.toVariable.getField(vd.id), vd.tpe, vd.tpe)(using newScope)))
      })

      new t.FunDef(
        instanceID(id), tin.map(t.TypeParameterDef(_)), x +: fs, t.BooleanType(), fullBody,
        Seq(t.DropVCs, t.Synthetic)
      ).setPos(sort)
    }
  }


  /* ====================================
   *            SORT CONVERT
   * ==================================== */

  // The sort conversion function depends only on the sort definition, so
  // we can again use a simple cache here
  private val sortConvertCache = new SimpleCache[s.ADTSort, t.FunDef]

  private def sortConvert(id: Identifier)(using context: TransformerContext): t.FunDef = {
    import context.{symbols, emptyScope => scope}
    import symbols.given
    val sort = symbols.getSort(id)
    sortConvertCache.cached(sort, context) {
      val (in, out) = (sort.typeArgs.map(_.freshen), sort.typeArgs.map(_.freshen))
      val tin = in.map(tp => scope.transform(tp).asInstanceOf[t.TypeParameter])
      val tout = out.map(tp => scope.transform(tp).asInstanceOf[t.TypeParameter])

      val x = "x" :: T(id)(tin*)
      val fs = tin zip tout map { case (i, o) => (i.id.name :: (i =>: o), i.id.name :: (o =>: i)) }

      val newScope = scope `converting` (in zip out zip fs flatMap {
        case ((ti, to), (vd1, vd2)) => Seq((ti, to) -> vd1.toVariable, (to, ti) -> vd2.toVariable)
      })

      val conversions = sort.typed(in).constructors zip sort.typed(out).constructors map { case (ci, co) =>
        (x.toVariable `is` ci.id, C(ci.id)(tout*)(ci.fields zip co.fields map { case (vi, vo) =>
          convert(x.toVariable.getField(vi.id), vi.tpe, vo.tpe)(using newScope)
        }*))
      }

      val fullBody = conversions.init.foldRight(conversions.last._2: Expr) {
        case ((cond, thenn), elze) => t.IfExpr(cond, thenn, elze)
      }

      new t.FunDef(
        convertID(id), (tin ++ tout).map(t.TypeParameterDef(_)), x +: fs.flatMap((vd1, vd2) => Seq(vd1, vd2)), T(id)(tout*), fullBody,
        Seq(t.DropVCs, t.Synthetic)
      ).setPos(sort)
    }
  }


  /* ====================================
   *    FIRST-ORDER SORT FUNCTIONS
   * ==================================== */

  /* A conversion between two instances of a sort, or a test of whether an instance of a sort is an instance
   * of another, is a call to a function that is specialized to these instances, up to the renaming of their
   * type parameters and variables. The conversions and tests of the type arguments are then inlined in its
   * body, instead of being passed as functions (see `sortConvert` and `sortInstance`), as type codes do for
   * the tests of encoded type parameters (see `typeCode`).
   *
   * In particular, the conversions of boxed type parameters (see `wrap`) are calls to `box` and `unbox`,
   * which would otherwise be passed as the lambdas `x => box(x)` and `x => unbox(x)`. Such lambdas are
   * equal to the uninterpreted functions of `box` and `unbox`, so a model could give them as their
   * interpretations, which would then be circular.
   *
   * There are finitely many such instances for regular sorts only, whose (transitive) fields only refer
   * to instances of sorts whose type arguments are type parameters of the sort (see `isRegular`). The
   * conversions and tests of instances of other sorts keep passing functions to `sortConvert` and
   * `sortInstance`, whose bodies then use these functions.
   */

  /** The conversion from `sort[from]` to `sort[to]` (or the test of whether a `sort[from]` is a `sort[to]`),
   *  whose type parameters are `T0`, `T1`, ... (of which `encoded` are encoded and `boxed` are boxed, see
   *  `Scope`, and `tested` are tested by type codes) and whose variables are `vars`.
   */
  private case class SortFunKey(test: Boolean, sort: Identifier, from: Seq[s.Type], to: Seq[s.Type], typeParams: Int,
                                encoded: Set[Int], boxed: Set[Int], tested: Seq[Int], vars: Seq[s.Variable],
                                hierarchy: Boolean = false)

  // The specialized functions, which are the same across runs since cached functions refer to them
  private val sortFun: SortFunKey => Identifier = new CachedID[SortFunKey](key =>
    FreshIdentifier((if (key.test) "is" else "as") + key.sort.name))
  private val sortFunKeys = ConcurrentLookupMap.empty[Identifier, SortFunKey]

  /** The conversion of `e` from `sort[tps1]` to `sort[tps2]`. */
  private def sortConversion(e: t.Expr, sort: Identifier, tps1: Seq[s.Type], tps2: Seq[s.Type])
                            (using scope: Scope): t.Expr = sortFunCall(false, e, sort, tps1, tps2)

  /** The conversion of `e` from the values of parametric hierarchy `root` at type arguments `tps1` to those at
   *  `tps2`, which is specialized as the conversions of sorts are. */
  private def hierarchyConversion(e: t.Expr, root: Identifier, tps1: Seq[s.Type], tps2: Seq[s.Type])
                                 (using scope: Scope): t.Expr = sortFunCall(false, e, root, tps1, tps2, hierarchy = true)

  /** Whether `e` of type `sort[tps1]` is an instance of `sort[tps2]`. */
  private def sortInstanceTest(e: t.Expr, sort: Identifier, tps1: Seq[s.Type], tps2: Seq[s.Type])
                              (using scope: Scope): t.Expr = sortFunCall(true, e, sort, tps1, tps2)

  private def sortFunCall(test: Boolean, e: t.Expr, sort: Identifier, tps1: Seq[s.Type], tps2: Seq[s.Type],
                          hierarchy: Boolean = false)
                         (using scope: Scope): t.Expr = {
    // An encoded type parameter is an `Object`, as `Any` is, so a conversion to or from it is the same as one
    // to or from `Any`. Erasing it lets the conversions of a value to a generic position (such as an argument
    // `LArray[T]` of a generic function) and to `Any` share their function, so that the solver doesn't need
    // induction to show that copies of the same conversion agree. Tests keep their type parameters, which
    // they may test by their codes.
    val (args1, args2) = if (test) (tps1, tps2) else (tps1.map(erasedBy), tps2.map(erasedBy))
    val (canon, tps, fvs, vars) = canonical(args1 ++ args2)
    val (from, to) = canon.splitAt(args1.size)
    val encoded = tps.indices.filter(i => scope.tparams(tps(i))).toOrderedSet
    val boxed = tps.indices.filter(i => scope.boxed(tps(i)) && !scope.tparams(tps(i))).toOrderedSet
    val tested = if (test) tps.indices.filter(i => scope.testers.contains(tps(i))) else Seq()
    val key = SortFunKey(test, sort, from, to, tps.size, encoded, boxed, tested, vars, hierarchy)
    val id = sortFun(key)
    sortFunKeys.putIfAbsent(id, key)

    // Encoded type parameters are objects, so the function doesn't depend on them but on their codes
    t.FunctionInvocation(id,
      tps.zipWithIndex.collect { case (tp, i) if !encoded(i) => scope.transform(tp) },
      (e +: tested.map(i => scope.testers(tps(i)))) ++ fvs.map(v => scope.transform(v))
    ).copiedFrom(e)
  }

  /** Whether the conversion of the values of `from` to `to` (canonical types without type parameters) widens them:
   *  it only boxes some of their first-order components into `Object`, so that the inverse conversion, which
   *  unboxes them, maps its results back to its arguments. */
  private def isWidening(from: s.Type, to: s.Type)(using context: TransformerContext): Boolean = (from, to) match {
    case _ if !context.isFirstOrderType(from, allowTypeParams = false) => false
    case _ if from == to => true
    case (_, s.AnyType()) => true
    case (s.ADTType(id1, tps1), s.ADTType(id2, tps2)) => id1 == id2 && (tps1 zip tps2).forall(isWidening.tupled)
    case (s.TupleType(tps1), s.TupleType(tps2)) => tps1.size == tps2.size && (tps1 zip tps2).forall(isWidening.tupled)
    case (s.ClassType(id1, tps1), s.ClassType(id2, tps2)) => id1 == id2 && (tps1 zip tps2).forall(isWidening.tupled)
    case _ => false
  }

  /** The specialized function `id`. */
  private def sortFunDefinition(id: Identifier)(using context: TransformerContext): t.FunDef = {
    import context.symbols
    import symbols.given
    val SortFunKey(test, sortID, from, to, nTps, encoded, boxed, tested, vars, isHierarchy) = sortFunKeys(id)
    val tps = (0 until nTps).map(canonTypeParam)
    val codeVds = tested.map(i => t.ValDef(FreshIdentifier("T" + i), code))
    // The type parameters and parameter of the function are those of the call, whose tested type parameters
    // are instantiated with their types in the scope of the call
    val carrier = new Scope(context.emptyScope.functions, encoded.map(tps), ExprMapping.empty, ExprMapping.empty, boxed.map(tps))
    given scope: Scope = carrier.testing(tested.map(tps) zip codeVds.map(_.toVariable))

    // The variables keep their identifiers, so that the body refers to the parameters
    val varVds = vars.map(v => t.ValDef(v.id, stripRefinements(scope.transform(v.tpe))))
    val varMap = varVds.map(vd => vd.id -> vd.toVariable).toOrderedMap
    def withParams(e: t.Expr): t.Expr = t.exprOps.postMap {
      case v: t.Variable if varMap.contains(v.id) => Some(varMap(v.id))
      case _ => None
    } (e)

    lazy val sort = symbols.getSort(sortID)
    val x = ("x" :: (
      if (isHierarchy) hierarchy(sortID, hierarchyArgs(from)) else carrier.transform(s.ADTType(sortID, from))
    )).toVariable
    lazy val constructors = sort.typed(from).constructors zip sort.typed(to).constructors

    // The conversion `body`, with the postcondition that the inverse conversion maps its results back to `x`
    // when it widens values of a first-order sort or hierarchy
    def injective(body: t.Expr, retType: t.Type): t.Expr =
      if (nTps == 0 && context.isFirstOrder(sortID) && (from zip to).forall(isWidening.tupled)) {
        val res = t.ValDef.fresh("res", retType)
        t.Ensuring(body, t.Lambda(Seq(res),
          t.Equals(sortFunCall(false, res.toVariable, sortID, to, from, isHierarchy), x)))
      } else body

    val (returnType, fullBody) = if (isHierarchy) {
      // The conversion of the values of a parametric hierarchy, of which unknown objects keep their fields
      val members = TypeEncoding.this.constructors(sortID).filterNot(isPlaceholder).map(symbols.getClass)
      val conversions = members.map { cd =>
        (x `is` cd.id, t.ADT(cd.id, hierarchyArgs(to), cd.typed(from).fields zip cd.typed(to).fields map { case (vi, vo) =>
          convert(x.getField(vi.id), vi.tpe, vo.tpe)
        }): t.Expr)
      } ++ (if (context.hasUnknowns(sortID)) Seq((x `is` hierarchyExt(sortID),
        moveUnknown(x, Some(sortID), Some(sortID), hierarchyArgs(from), hierarchyArgs(to)))) else Seq())
      val body = conversions.init.foldRight(conversions.last._2) {
        case ((cond, thenn), elze) => t.IfExpr(cond, thenn, elze)
      }
      // A widening conversion is injective, as for sorts below. Unknown objects keep their fields.
      val retType = hierarchy(sortID, hierarchyArgs(to))
      (retType, injective(body, retType))
    } else if (test) {
      (t.BooleanType(), t.orJoin(constructors map { case (ci, co) =>
        (x `is` ci.id) && t.andJoin(ci.fields zip co.fields map { case (vi, vo) =>
          instanceOf(x.getField(vi.id), vi.tpe, vo.tpe)
        })
      }))
    } else {
      val conversions = constructors map { case (ci, co) =>
        (x `is` ci.id, C(ci.id)(to.map(scope.transform)*)(ci.fields zip co.fields map { case (vi, vo) =>
          convert(x.getField(vi.id), vi.tpe, vo.tpe)
        }*))
      }
      val body = conversions.init.foldRight(conversions.last._2: t.Expr) {
        case ((cond, thenn), elze) => t.IfExpr(cond, thenn, elze)
      }
      // A widening conversion is injective, as its inverse maps its results back to its arguments. This holds by
      // construction (by induction on the values), and the postcondition gives it to the solver, which would
      // otherwise need induction to show that equal conversions come from equal values.
      val retType = scope.transform(s.ADTType(sortID, to))
      (retType, injective(body, retType))
    }

    new t.FunDef(
      id,
      tps.zipWithIndex.collect { case (tp, i) if !encoded(i) => t.TypeParameterDef(carrier.transform(tp).asInstanceOf[t.TypeParameter]) },
      (x.toVal +: codeVds) ++ varVds,
      returnType,
      withParams(fullBody),
      Seq(t.DropVCs, t.Synthetic)
    ).setPos(if (isHierarchy) symbols.getClass(sortID).getPos else sort.getPos)
  }

  /** The specialized functions that `funs` call, transitively, apart from `known` ones. */
  private def sortFunDefinitions(funs: Iterable[t.FunDef], known: Set[Identifier])
                                (using context: TransformerContext): Seq[t.FunDef] = {
    def callsIn(fd: t.FunDef): Set[Identifier] = {
      var res = OrderedSet.empty[Identifier]
      val traverser = new t.ConcreteStainlessSelfTreeTraverser {
        override def traverse(e: t.Expr): Unit = e match {
          case t.FunctionInvocation(id, _, _) if sortFunKeys.contains(id) => res += id; super.traverse(e)
          case _ => super.traverse(e)
        }
      }
      traverser.traverse(fd)
      res
    }

    var todo = funs.flatMap(callsIn).toOrderedSet -- known
    var definitions = OrderedMap.empty[Identifier, t.FunDef]
    while (todo.nonEmpty) {
      val id = todo.head
      val fd = sortFunDefinition(id)
      definitions += id -> fd
      todo = todo.tail ++ (callsIn(fd) -- definitions.keySet -- known)
    }
    definitions.values.toSeq.sortBy(_.id.globalId)
  }


  /* =====================================
   *    TRANSFORMATION/ENCODING CONTEXT
   * ===================================== */

  /* Stores meta-data about functions useful during encoding.
   *
   * @param fun - function abstraction (FunDef or LocalFunDef)
   * @param outer - the scope in which the local function definition occurred
   * @param tparams - the type parameters that should be encoded to type codes
   */
  protected case class FunInfo(fun: s.FunAbstraction, tparams: Set[Int])

  protected class ExprMapping private(underlying: Map[(s.Type, Option[s.Type]), t.Expr]) {
    def contains(p: (s.Type, s.Type)): Boolean = underlying contains (p._1 -> Some(p._2))
    def contains(tpe: s.Type): Boolean = underlying contains (tpe -> None)
    def isEmpty: Boolean = underlying.isEmpty
    /** Whether some pairs of types are mapped, which only the generic sort functions do. */
    def hasPairs: Boolean = underlying.keys.exists(_._2.isDefined)

    def apply(p: (s.Type, s.Type)): t.Expr = underlying apply (p._1 -> Some(p._2))
    def apply(tpe: s.Type): t.Expr = underlying apply (tpe -> None)

    def ++(ps: Iterable[((s.Type, s.Type), t.Expr)]): ExprMapping =
      new ExprMapping(underlying ++ ps.map { case ((t1, t2), e) => ((t1, Some(t2)), e) })
    def ++(ps: Iterable[(s.Type, t.Expr)])(using DummyImplicit): ExprMapping =
      new ExprMapping(underlying ++ ps.map { case (tpe, e) => ((tpe, None), e) })

    override def toString = underlying.toString
  }

  protected object ExprMapping {
    def empty: ExprMapping = new ExprMapping(OrderedMap.empty)
  }

  protected class Scope private(
    override val s: self.s.type,
    override val t: self.t.type,
    val functions: Map[Identifier, FunInfo],
    val tparams: Set[s.TypeParameter],
    val testers: ExprMapping,
    val converters: ExprMapping,
    val boxed: Set[s.TypeParameter],
  )(using val context: TransformerContext, override val symbols: context.symbols.type) extends TransformerWithType {

    def this(functions: Map[Identifier, FunInfo],
             tparams: Set[self.s.TypeParameter],
             testers: ExprMapping,
             converters: ExprMapping,
             boxed: Set[self.s.TypeParameter])(using context: TransformerContext) =
      this(self.s, self.t, functions, tparams, testers, converters, boxed)(using context, context.symbols)

    protected given givenScope: this.type = this
    import symbols.{let => _, forall => _, _}

    def converting(ps: Iterable[((s.Type, s.Type), t.Expr)]): Scope =
      new Scope(functions, tparams, testers, converters ++ ps, boxed)

    def testing(ps: Iterable[((s.Type, s.Type), t.Expr)]): Scope =
      new Scope(functions, tparams, testers ++ ps, converters, boxed)
    def testing(ps: Iterable[(s.Type, t.Expr)])(using DummyImplicit): Scope =
      new Scope(functions, tparams, testers ++ ps, converters, boxed)
    def testing(p: (s.Type, t.Expr)): Scope =
      new Scope(functions, tparams, testers ++ Seq(p), converters, boxed)

    /** Box the values of type parameters `tps` when they reach encoded functions, see `wrap`. */
    def boxing(tps: Iterable[s.TypeParameter]): Scope =
      new Scope(functions, tparams, testers, converters, boxed ++ tps)

    override def transform(tp: s.Type): t.Type = tp match {
      case s.AnyType() => ref.copiedFrom(tp)
      case s.NothingType() =>
        refinement(("x" :: ref.copiedFrom(tp)).copiedFrom(tp)) {
          x => t.Annotated(t.BooleanLiteral(false).copiedFrom(tp), Seq(t.DropConjunct)).copiedFrom(tp)
        }.copiedFrom(tp)

      case s.UnknownType(_) => transform(s.AnyType().copiedFrom(tp))

      case ct: s.ClassType if context.hierarchyOf(ct.id).isDefined =>
        val root = context.hierarchyOf(ct.id).get
        val parametric = context.isParametric(root)
        val rootType =
          if (parametric) s.ClassType(root, ct.tps).copiedFrom(tp)
          else erased(s.ClassType(root, symbols.getClass(root).typeArgs).copiedFrom(tp))
        val args = sortArgs(root, ct)(using this)
        refinement(("x" :: hierarchy(root, args).copiedFrom(tp)).copiedFrom(tp)) { x =>
          val test =
            // The unknown objects of the sort that are members of none of its placeholders aren't values
            if (context.hasUnknowns(root) && ct.id == root)
              if (inSortFields.get) t.FunctionInvocation(hierarchyKnownID(root), args, Seq(x)).copiedFrom(tp)
              else context.knownBody(root, x)
            else instanceOf(x, rootType, ct)
          t.Annotated(test, Seq(t.DropConjunct)).copiedFrom(tp)
        }.copiedFrom(tp)

      case ct: s.ClassType =>
        refinement(("x" :: ref.copiedFrom(tp)).copiedFrom(tp)) {
          x => t.Annotated(instanceOf(x, s.AnyType().copiedFrom(tp), ct), Seq(t.DropConjunct)).copiedFrom(tp)
        }.copiedFrom(tp)

      case s.TypeBounds(_, s.AnyType(), _) => ref.copiedFrom(tp)
      case s.TypeBounds(_, upperBound, _) =>
        refinement(("x" :: ref.copiedFrom(tp)).copiedFrom(tp)) {
          x => t.Annotated(instanceOf(x, s.AnyType().copiedFrom(tp), upperBound), Seq(t.DropConjunct)).copiedFrom(tp)
        }.copiedFrom(tp)

      case ta: s.TypeApply if ta.isAbstract =>
        transform(ta.bounds)

      case ta: s.TypeApply if !ta.isAbstract =>
        transform(ta.resolve)

      case tp: s.TypeParameter if testers `contains` tp =>
        refinement(("x" :: ref.copiedFrom(tp)).copiedFrom(tp)) {
          x => t.Annotated(instanceOf(x, s.AnyType().copiedFrom(tp), tp), Seq(t.DropConjunct)).copiedFrom(tp)
        }.copiedFrom(tp)

      case tp: s.TypeParameter if tparams contains tp => ref.copiedFrom(tp)

      case tp: s.TypeParameter => super.transform(tp.copy(
        flags = tp.flags.filterNot { case (_: s.Variance | _: s.Bounds) => true case _ => false }
      ).copiedFrom(tp))

      case _ => super.transform(tp)
    }

    def in(id: Identifier): Scope = {
      assert((functions contains id) || (classes contains id))
      val extraTParams = functions.get(id).map { case FunInfo(fun, tparams) =>
        fun.tparams.map(_.tp).zipWithIndex.collect { case (tp, i) if tparams(i) => tp }
      }.getOrElse(classes(id).typeArgs)
      new Scope(functions, tparams ++ extraTParams, testers, converters, boxed)
    }

    override def transform(e: s.Expr, inType: s.Type): t.Expr = e match {
      case s.ClassConstructor(ct, args) if isPlaceholder(ct.id)(using symbols) =>
        throw inox.FatalError(s"Unexpected construction of the placeholder ${ct.id}")

      // The values of the classes of parametric hierarchies keep their type arguments
      case s.ClassConstructor(ct, args) if parametricHierarchyOf(ct)(using this).isDefined =>
        convert(t.ADT(ct.id, hierarchyArgs(ct.tps)(using this), (ct.tcd.fields zip args).map {
          case (vd, arg) => convert(transform(arg), arg.getType, vd.tpe)
        }).copiedFrom(e), ct, inType)

      case s.ClassConstructor(ct, args) =>
        convert(t.ADT(ct.id, Seq(), (erased(ct).tcd.fields zip args).map {
          case (vd, arg) => convert(transform(arg), arg.getType, vd.tpe)
        }).copiedFrom(e), ct, inType)

      case s.ClassSelector(expr, id) =>
        val ct = expr.getType match {
          case ct: s.ClassType if parametricHierarchyOf(ct)(using this).isDefined => ct
          case tpe => erased(tpe).asInstanceOf[s.ClassType]
        }
        val field = ct.tcd.fields.find(_.id == id).get
        val selected =
          if (isPlaceholder(ct.id)(using symbols))
            placeholderSelect(transform(expr), ct.id, id, sortArgs(context.hierarchyOf(ct.id).get, ct)(using this))(using context)
          else t.ADTSelector(transform(expr), id).copiedFrom(e)
        convert(selected, field.getType, inType)

      case s.IsInstanceOf(expr, tpe) =>
        instanceOf(transform(expr), expr.getType, tpe).copiedFrom(e)

      case s.AsInstanceOf(expr, tpe) =>
        val vd = t.ValDef.fresh("x", transform(expr.getType)).copiedFrom(e)
        val cond = instanceOf(vd.toVariable, expr.getType, tpe).copiedFrom(e)
        if (cond == BooleanLiteral(true))
          convert(transform(expr), expr.getType, inType)
        else
          convert(t.Let(vd, transform(expr), t.Assert(
            cond,
            Some("Cast error"),
            convert(vd.toVariable, expr.getType, tpe).copiedFrom(e)
          ).copiedFrom(e)).copiedFrom(e), tpe, inType)

      case fi @ s.FunctionInvocation(id, tps, args) =>
        val funScope = this `in` id
        val FunInfo(fun, tparams) = functions(id)
        val tpSubst = (fun.tparams.map(_.tp) zip tps).zipWithIndex.map {
          case ((tp, tpe), i) => tp -> (if (tparams(i)) tp else tpe)
        }.toOrderedMap

        convert(t.FunctionInvocation(id,
          tps.zipWithIndex.collect { case (tp, i) if !tparams(i) => transform(tp) },
          tps.zipWithIndex.collect { case (tp, i) if tparams(i) =>
            typeArgCode(tp)
          } ++ (fun.params zip args).map { case (vd, arg) =>
            convert(transform(arg), arg.getType, s.typeOps.instantiateType(vd.tpe, tpSubst))(using funScope)
          }).copiedFrom(e), s.typeOps.instantiateType(fun.returnType.getType, tpSubst), inType)(using funScope)

      case app @ s.ApplyLetRec(id, tparams, tpe, tps, args) =>
        val funScope = this `in` id
        val FunInfo(fun, ctparams) = functions(id)
        val tpSubst = (fun.tparams.map(_.tp) zip tps).zipWithIndex.map {
          case ((tp, tpe), i) => tp -> (if (ctparams(i)) tp else tpe)
        }.toOrderedMap

        val nparams = tparams.zipWithIndex.collect { case (tp, i) if ctparams(i) => code.copiedFrom(tp) }

        convert(t.ApplyLetRec(
          id,
          tparams.zipWithIndex.collect { case (tp, i) if !ctparams(i) => transform(tp).asInstanceOf[t.TypeParameter] },
          t.FunctionType(nparams ++ tpe.from.map(funScope.transform), funScope.transform(tpe.to)).copiedFrom(tpe),
          tps.zipWithIndex.collect { case (tp, i) if !ctparams(i) => transform(tp) },
          tps.zipWithIndex.collect {  case (tp, i) if ctparams(i) =>
            typeArgCode(tp)
          } ++ (fun.params zip args).map { case (vd, arg) =>
            convert(transform(arg), arg.getType, s.typeOps.instantiateType(vd.tpe, tpSubst))(using funScope)
          }).copiedFrom(app), s.typeOps.instantiateType(fun.returnType.getType, tpSubst), inType)(using funScope)

      case s.LetRec(fds, body) =>
        val funs = fds.map(fd => s.Inner(fd))
        val newFuns = funs.map(transform(_))
        val newBody = transform(body, inType)
        t.LetRec(newFuns.map(_.toLocal), newBody).copiedFrom(e)

      // `TransformerWithType` types the patterns of a match against the upper bound of a type parameter, but the
      // scrutinee of an encoded type parameter is an `Object`: typing them against the type parameter itself makes
      // them unwrap it, as `isInstanceOf` does.
      case s.MatchExpr(scrut, cses) if isObject(scrut.getType) && !isObject(widen(scrut.getType)) =>
        t.MatchExpr(
          transform(scrut),
          cses.map { case cse @ s.MatchCase(pat, guard, rhs) =>
            t.MatchCase(
              transform(pat, scrut.getType),
              guard.map(transform(_, s.BooleanType())),
              transform(rhs, inType)
            ).copiedFrom(cse)
          }
        ).copiedFrom(e)

      // `TransformerWithType` compares values at the widened upper bound of their types, which is `Any` for type
      // parameters, but values of a boxed type parameter can be compared without boxing them
      case s.Equals(lhs, rhs) if (lhs.getType, rhs.getType) match {
        case (tp: s.TypeParameter, tp2) => tp == tp2 && boxed(tp) && !tparams(tp)
        case _ => false
      } => t.Equals(transform(lhs, lhs.getType), transform(rhs, rhs.getType)).copiedFrom(e)

      // push conversions down into branches/leaves
      case (_: s.IfExpr | _: s.MatchExpr | _: s.Let) => super.transform(e, inType)

      // and below specifications, which must stay at the top of function bodies
      case (_: s.Require | _: s.Decreases) => super.transform(e, inType)

      // the postcondition then receives the converted result, so convert it back to the type of its parameter
      case s.Ensuring(body, pred @ s.Lambda(Seq(vd), post)) if !sameEncoding(inType, vd.getType) =>
        val res = t.ValDef(vd.id.freshen, transform(inType)).copiedFrom(vd)
        t.Ensuring(
          transform(body, inType),
          t.Lambda(Seq(res), t.Let(
            transform(vd),
            convert(res.toVariable, inType, vd.getType),
            transform(post, s.BooleanType())
          ).copiedFrom(post)).copiedFrom(pred)
        ).copiedFrom(e)

      case _: s.Ensuring => super.transform(e, inType)

      case e if isObject(e.getType) != isObject(inType) =>
        convert(transform(e), e.getType, inType)

      case _ =>
        super.transform(e, inType)
    }

    private def instanceOfPattern(inner: t.Pattern, in: s.Type, tpe: s.Type): t.Pattern =
      if (isSubtypeOf(in, tpe) && isObject(tpe) == isObject(in)) {
        inner
      } else {
        t.UnapplyPattern(
          None, Seq(
            \(("x" :: transform(in)).copiedFrom(inner))(x => instanceOf(x, in, tpe)).copiedFrom(inner),
            \(("x" :: transform(in)).copiedFrom(inner))(x => convert(x, in, tpe)).copiedFrom(inner)
          ), unapplyAny.id, Seq(transform(in), transform(tpe)), Seq(inner)
        ).copiedFrom(inner)
      }

    private def withRefine(vd: s.ValDef)(body: => t.Pattern): t.Pattern =
      vd.tpe match {
        case s.RefinementType(vd1, pred) => 
          withRefine(vd1) {
            t.RefinementPattern(body, t.Lambda(Seq(transform(vd1)), transform(pred)))
          }
        case _ => body
      }

    override def transform(pat: s.Pattern, tpe: s.Type): t.Pattern = pat match {
      case s.WildcardPattern(None) => t.WildcardPattern(None).copiedFrom(pat)
      case s.WildcardPattern(Some(vd)) if isObject(vd.tpe) && isObject(tpe) =>
        t.WildcardPattern(Some(transform(vd))).copiedFrom(pat)
      case s.WildcardPattern(Some(vd)) =>
        withRefine(vd) {
          instanceOfPattern(t.WildcardPattern(Some(transform(vd))).copiedFrom(pat), tpe, vd.getType)
        }.copiedFrom(pat)

      case s.InstanceOfPattern(ob, tp) =>
        instanceOfPattern(t.WildcardPattern(ob map transform).copiedFrom(pat), tpe, tp)

      case s.ClassPattern(ob, ct, subs) => tpe match {
        case cti: s.ClassType if (
          (cti +: cti.tcd.descendants.map(_.toType)).exists(isSubtypeOf(_, ct)) &&
          (!(ct.tcd.cd.flags contains s.IsAbstract) && ct.tcd.children.isEmpty) &&
          !(ct.tcd.cd.flags contains s.IsPlaceholder) &&
          sameEncoding(cti, ct)
        ) =>
          val parametric = parametricHierarchyOf(ct)(using this).isDefined
          val erasedTps = ct.tps.map(tp => if (isObject(tp) || parametric) tp else s.AnyType().copiedFrom(tp))
          val semiErased = ct.copy(tps = erasedTps).copiedFrom(ct)
          t.ADTPattern(
            ob map transform, ct.id, if (parametric) hierarchyArgs(ct.tps)(using this) else Seq(),
            subs zip semiErased.tcd.fields map { case (sub, vd) => transform(sub, vd.getType) }
          ).copiedFrom(pat)

        case _ if parametricHierarchyOf(ct)(using this).isDefined =>
          instanceOfPattern(t.UnapplyPattern(
            ob map transform, Seq(), unapplyID(ct.id), hierarchyArgs(ct.tps)(using this),
            subs zip ct.tcd.fields map { case (sub, vd) => transform(sub, vd.getType) }
          ).copiedFrom(pat), tpe, ct)

        case _ =>
          instanceOfPattern(t.UnapplyPattern(
            ob map transform, Seq(), unapplyID(ct.id), Seq(),
            subs zip erased(ct).tcd.fields map { case (sub, vd) => transform(sub, vd.getType) }
          ).copiedFrom(pat), tpe, ct)
      }

      case s.ADTPattern(ob, id, tps, subs) =>
        val sort = s.ADTType(getConstructor(id).sort, tps).copiedFrom(tpe)
        // Patterns can't test the refinements of type arguments, which are erased at runtime: the
        // instance check is on the unrefined sort (the type of the scrutinee has no refinements either,
        // see `TransformerWithType`)
        instanceOfPattern(super.transform(pat, sort), tpe, sort.getType)

      case s.TuplePattern(None, subs) => tpe match {
        case s.TupleType(tps) if subs.size == tps.size => super.transform(pat, tpe)
        case _ =>
          val tt = s.TupleType(subs.map(sub => s.AnyType().copiedFrom(sub))).copiedFrom(pat)
          instanceOfPattern(super.transform(pat, tt), tpe, tt)
      }

      case s.TuplePattern(Some(vd), subs) =>
        withRefine(vd) {
          instanceOfPattern(super.transform(pat, vd.getType), tpe, vd.getType)
        }.copiedFrom(pat)

      case s.AlternativePattern(None, subs) =>
        t.AlternativePattern(None, subs.map(transform)).copiedFrom(pat)

      case s.AlternativePattern(Some(vd), subs) =>
        withRefine(vd) {
          instanceOfPattern(t.AlternativePattern(Some(transform(vd)), subs.map(transform)).copiedFrom(pat), tpe, vd.getType)
        }.copiedFrom(pat)

      case s.RefinementPattern(pat, pred) =>
        t.RefinementPattern(transform(pat, tpe.getType), transform(pred).asInstanceOf[t.Lambda]).copiedFrom(pat)

      case up @ s.UnapplyPattern(ob, recs, id, tps, subs) =>
        val funScope = this `in` id
        val FunInfo(fun, tparams) = functions(id)
        val tpSubst = (fun.tparams.map(_.tp) zip tps).zipWithIndex.map {
          case ((tp, tpe), i) => tp -> (if (tparams(i)) tp else tpe)
        }.toOrderedMap

        t.UnapplyPattern(
          ob map transform,
          tps.zipWithIndex.flatMap { case (tp, i) =>
            if (tparams(i)) Seq(
              typeArgCode(tp),
              \(("x" :: ref).copiedFrom(tp))(x => unwrap(x, tp)).copiedFrom(tp)
            ) else Seq.empty[t.Expr]
          } ++ (recs zip fun.params.init).map {
            case (r, vd) => convert(transform(r), r.getType, s.typeOps.instantiateType(vd.tpe, tpSubst))(using funScope)
          }, id, tps.zipWithIndex.collect { case (tp, i) if !tparams(i) => transform(tp) },
          subs zip up.subTypes(tpe) map (p => transform(p._1, p._2))
        ).copiedFrom(pat)

      case s.LiteralPattern(ob, lit) =>
        instanceOfPattern(super.transform(pat, lit.getType), tpe, lit.getType)
    }

    override def transform(fd: s.FunDef): t.FunDef = transform(s.Outer(fd)).toFun

    def transform(fd: s.FunAbstraction): t.FunAbstraction = {
      val FunInfo(_, tparams) = functions(fd.id)

      val ntparams = fd.tparams.zipWithIndex.collect { case (tpd, i) if !tparams(i) => transform(tpd) }

      val (scope, tparamParams) = fd.tparams.map(_.tp).zipWithIndex
        .collect { case (tp, i) if tparams(i) => tp }
        .foldLeft((
          // Sort invariants keep the type parameters of their sort (see `Scope.empty`), and box their values
          if (fd.flags contains s.IsInvariant) (this `in` fd.id).boxing(fd.tparams.map(_.tp)) else (this `in` fd.id),
          Seq[t.ValDef]())) {
          case ((scope, vds), tp) =>
            // The bounds of `tp` are part of its test, see `isOfCode`
            val vd = t.ValDef(tp.id.freshen, code.copiedFrom(tp)).copiedFrom(tp)
            (scope.testing(tp -> vd.toVariable), vds :+ vd)
        }

      fd.to(t)(
        fd.id,
        ntparams,
        tparamParams ++ fd.params.map(scope.transform(_)),
        scope.transform(fd.returnType),
        scope.transform(fd.fullBody, fd.returnType.getType),
        fd.flags map scope.transform
      )
    }
  }

  private object Scope {
    def empty(using context: TransformerContext): Scope = {
      import context.symbols
      import symbols.{given, _}

      // The info of `fun`, and the functions whose infos it read
      def computeInfo(fun: s.FunAbstraction)(infos: Map[Identifier, FunInfo]): (FunInfo, Set[Identifier]) = {
        val tparams: Seq[s.TypeParameter] = fun.tparams.map(_.tp)
        var simple: Set[s.TypeParameter] = tparams.toOrderedSet
        var read: Set[Identifier] = OrderedSet.empty
        def infoOf(id: Identifier): FunInfo = { read += id; infos(id) }

        class Traverser(override val s: self.s.type, override val t: self.s.type)
                       (using override val symbols: context.symbols.type)
          extends TransformerWithType {

          override def transform(pat: s.Pattern, in: s.Type): t.Pattern = pat match {
            case s.InstanceOfPattern(_, tpe) if leastUpperBound(tpe, in) == s.AnyType() =>
              simple --= s.typeOps.typeParamsOf(in.getType)
              simple --= s.typeOps.typeParamsOf(tpe.getType)
              super.transform(pat, in)

            // The classes of parametric hierarchies keep their type arguments, as ADTs do
            case s.ClassPattern(_, ct, _) if context.hierarchyOf(ct.id).exists(context.isParametric) =>
              if (leastUpperBound(ct, in) == s.AnyType()) {
                simple --= s.typeOps.typeParamsOf(in.getType)
                simple --= s.typeOps.typeParamsOf(ct.getType)
              }
              super.transform(pat, in)

            case s.ClassPattern(_, ct, _) =>
              if (leastUpperBound(ct, in) == s.AnyType()) {
                simple --= s.typeOps.typeParamsOf(in.getType)
              }
              simple --= s.typeOps.typeParamsOf(ct.getType)
              super.transform(pat, in)

            case s.ADTPattern(ob, id, tps, subs) =>
              if (leastUpperBound(in, s.ADTType(getConstructor(id).sort, tps)) == s.AnyType()) {
                simple --= s.typeOps.typeParamsOf(in.getType)
                tps.foreach(tp => simple --= s.typeOps.typeParamsOf(tp.getType))
              }
              super.transform(pat, in)

            case s.TuplePattern(ob, subs) => widen(in.getType) match {
              case s.TupleType(tps) if tps.size == subs.size =>
                super.transform(pat, in)
              case _ =>
                simple --= s.typeOps.typeParamsOf(in.getType)
                super.transform(pat, in)
            }

            case s.AlternativePattern(ob, subs) =>
              simple --= s.typeOps.typeParamsOf(in.getType)
              super.transform(pat, in)

            case s.RefinementPattern(pat, pred) =>
              simple --= s.typeOps.typeParamsOf(in.getType)
              super.transform(pat, in)

            case up @ s.UnapplyPattern(ob, recs, id, tps, subs) =>
              val tparams = infoOf(id).tparams
              simple --= tps.zipWithIndex.flatMap { case (tp, i) =>
                if (tparams(i)) s.typeOps.typeParamsOf(tp.getType)
                else OrderedSet.empty[s.TypeParameter]
              }
              super.transform(pat, in)

            case s.LiteralPattern(_, lit) if leastUpperBound(lit.getType, in) == s.AnyType() =>
              simple --= s.typeOps.typeParamsOf(in.getType)
              super.transform(pat, in)

            case _ => super.transform(pat, in)
          }

          override def transform(e: s.Expr, tpe: s.Type): t.Expr = e match {
            case s.IsInstanceOf(expr, tp) if leastUpperBound(expr.getType, tp) == s.AnyType() =>
              simple --= s.typeOps.typeParamsOf(expr.getType)
              simple --= s.typeOps.typeParamsOf(tp.getType)
              super.transform(e, tpe)

            case s.AsInstanceOf(expr, tp) if leastUpperBound(expr.getType, tp) == s.AnyType() =>
              simple --= s.typeOps.typeParamsOf(expr.getType)
              simple --= s.typeOps.typeParamsOf(tp.getType)
              super.transform(e, tpe)

            // A value of a generic ADT type used as `Any` is converted to `Object`, along with the values of
            // its type parameters, which therefore can't be simple
            case _ if tpe == s.AnyType() && (e.getType match {
              case s.ADTType(_, tps) => tps.nonEmpty
              case s.ClassType(id, tps) => tps.nonEmpty && context.hierarchyOf(id).exists(context.isParametric)
              case _ => false
            }) =>
              simple --= s.typeOps.typeParamsOf(e.getType)
              transform(e, e.getType)

            case s.FunInvocation(id, tps, args, _) =>
              val tparams = infoOf(id).tparams
              simple --= tps.zipWithIndex.flatMap { case (tp, i) =>
                if (tparams(i)) s.typeOps.typeParamsOf(tp.getType)
                else OrderedSet.empty[s.TypeParameter]
              }
              super.transform(e, tpe)

            case _ => super.transform(e, tpe)
          }

          override def transform(tpe: s.Type): t.Type = tpe match {
            case s.ClassType(id, tps) if !context.hierarchyOf(id).exists(context.isParametric) =>
              simple --= tps.flatMap(tp => s.typeOps.typeParamsOf(tp))
              super.transform(tpe)

            case tp: s.TypeParameter if simple(tp) =>
              val bounds = tp.flags.collect {
                case s.Bounds(lo, hi) => Seq(lo, hi)
              }.flatten.toOrderedSet

              val boundParams = tparams.filter(bounds.flatMap(s.typeOps.typeParamsOf))

              if (bounds.nonEmpty) {
                simple -= tp
                boundParams foreach { param =>
                  simple -= param
                }
              }

              super.transform(tpe)

            case _ => super.transform(tpe)
          }
        }

        val traverser = new Traverser(self.s, self.s)(using context.symbols)

        fun.tparams map (traverser.transform(_))
        fun.params map (traverser.transform(_))
        traverser.transform(fun.returnType)
        traverser.transform(fun.fullBody, fun.returnType.getType)
        fun.flags map (traverser.transform(_))

        // Sort invariants must keep the type parameters of their sort. When they call functions whose type
        // parameters are encoded, the values of their type parameters are boxed (see `wrap`).
        if (fun.flags contains s.IsInvariant) simple = tparams.toOrderedSet

        val nonSimpleParamsIndices = tparams.zipWithIndex.collect {
          case (tp, i) if !simple(tp) => i
        }.toOrderedSet

        (FunInfo(fun, nonSimpleParamsIndices), read)
      }

      val functions = context.symbols.functions.values.toSeq.flatMap { fd =>
        val inners = s.exprOps.collect {
          case s.LetRec(fds, _) => fds.toOrderedSet
          case _ => OrderedSet.empty[s.LocalFunDef]
        } (fd.fullBody)

        Seq(s.Outer(fd)) ++ inners.map(s.Inner(_))
      }

      // The infos are computed to a fixpoint. Only the type parameters of a function can be non-simple, so
      // functions without any keep their initial info. After the first round, a function is computed again
      // only if the info of a function it read changed in the previous round.
      var infos: Map[Identifier, FunInfo] = functions.map(fun => fun.id -> FunInfo(fun, OrderedSet.empty)).toOrderedMap
      val generic = functions.filter(_.tparams.nonEmpty)
      var reads: Map[Identifier, Set[Identifier]] = OrderedMap.empty
      var pending = generic
      while (pending.nonEmpty) {
        val computed = pending.map(fun => fun.id -> computeInfo(fun)(infos))
        val changed = computed.collect { case (id, (info, _)) if info != infos(id) => id }.toOrderedSet
        reads ++= computed.map { case (id, (_, read)) => id -> read }
        infos ++= computed.map { case (id, (info, _)) => id -> info }
        pending = if (changed.isEmpty) Seq() else generic.filter(fun => reads(fun.id).exists(changed))
      }

      new Scope(infos, OrderedSet.empty, ExprMapping.empty, ExprMapping.empty, OrderedSet.empty)
    }
  }

  override protected def getContext(symbols: s.Symbols) = new TransformerContext(symbols)

  protected class TransformerContext(val symbols: s.Symbols) {
    import symbols.{given, _}
    given emptyScope: Scope = Scope.empty(using this)

    private val regularSorts = ConcurrentLookupMap.empty[Identifier, Boolean]

    /** Whether the instances of sort `id` that its values contain are finitely many (see `sortFunCall`). */
    def isRegular(id: Identifier): Boolean = regularSorts.getOrElseUpdate(id, {
      var seen = OrderedSet.empty[s.ADTType]
      var todo = List(s.ADTType(id, symbols.getSort(id).typeArgs))
      while (todo.nonEmpty && seen.size <= 100) {
        val tpe = todo.head
        todo = todo.tail
        if (!seen(tpe)) {
          seen += tpe
          todo ++= tpe.getSort.constructors.flatMap(_.fields).flatMap(vd => s.typeOps.collect[s.ADTType] {
            case at: s.ADTType => OrderedSet(at)
            case _ => OrderedSet.empty
          } (vd.tpe))
        }
      }
      todo.isEmpty
    })

    private val firstOrderSorts = scala.collection.concurrent.TrieMap.empty[Identifier, Boolean]  // scalafix:ok NoHashCollections; lookups only

    /** The parametric hierarchy (by its root) whose classes are the values of `tpe`, if any. */
    private def parametricRoot(tpe: s.ClassType): Option[Identifier] = hierarchyOf(tpe.id).filter(isParametric)

    /** The types of the fields of the values of `id`, a regular sort or the root of a parametric hierarchy (whose
     *  unknown objects only have fields that don't depend on its type arguments). */
    private def fieldTypes(id: Identifier): Seq[s.Type] =
      if (symbols.sorts.contains(id)) symbols.getSort(id).constructors.flatMap(_.fields).map(_.tpe)
      else symbols.classes.values.toSeq.filter(cd => hierarchyOf(cd.id) == Some(id)).flatMap(_.fields).map(_.tpe)

    /** Whether the values of `id`, a regular sort or the root of a parametric hierarchy, are first-order: built
     *  from constructors, tuples and primitive values only, so that two values are equal exactly when their
     *  components are (see `isWidening`). */
    def isFirstOrder(id: Identifier): Boolean = firstOrderSorts.getOrElseUpdate(id,
      (!symbols.sorts.contains(id) || isRegular(id)) && {
        var seen = OrderedSet.empty[Identifier]
        var todo = List(id)
        var ok = true
        while (ok && todo.nonEmpty) {
          val sid = todo.head
          todo = todo.tail
          if (!seen(sid)) {
            seen += sid
            for (tpe <- fieldTypes(sid)) {
              ok &&= isFirstOrderType(tpe, allowTypeParams = true, nested = false)
              todo ++= s.typeOps.collect[Identifier] {
                case s.ADTType(sid2, _) => OrderedSet(sid2)
                case ct: s.ClassType => parametricRoot(ct).fold(OrderedSet.empty[Identifier])(OrderedSet(_))
                case _ => OrderedSet.empty
              } (tpe)
            }
          }
        }
        ok
      })

    /** Whether `tpe` is built from sorts and classes (first-order ones, if `nested`), tuples, primitive types and
     *  `Any` (and type parameters, if allowed). The values of classes of hierarchies that aren't parametric don't
     *  depend on their type arguments, which their conversions then leave unchanged. */
    def isFirstOrderType(tpe: s.Type, allowTypeParams: Boolean, nested: Boolean = true): Boolean = tpe match {
      case _: s.TypeParameter => allowTypeParams
      case s.AnyType() | s.IntegerType() | s.BooleanType() | s.CharType() | s.RealType() | s.StringType() |
           s.UnitType() | s.BVType(_, _) | s.FPType(_, _) => true
      case s.TupleType(tps) => tps.forall(isFirstOrderType(_, allowTypeParams, nested))
      case s.ADTType(sid, tps) => tps.forall(isFirstOrderType(_, allowTypeParams, nested)) && (!nested || isFirstOrder(sid))
      case ct @ s.ClassType(_, tps) => parametricRoot(ct) match {
        case Some(root) => tps.forall(isFirstOrderType(_, allowTypeParams, nested)) && (!nested || isFirstOrder(root))
        case None => true
      }
      case _ => false
    }

    private val (tplSizes, funSizes, bvSizes, fpSizes) = {
      var tplSizes: Set[Int] = OrderedSet.empty
      var funSizes: Set[Int] = OrderedSet.empty
      var bvSizes: Set[(Boolean, Int)] = OrderedSet.empty
      var fpSizes: Set[(Int, Int)] = OrderedSet.empty

      object traverser extends s.ConcreteOOSelfTreeTraverser {
        override def traverse(pat: s.Pattern): Unit = pat match {
          case s.TuplePattern(_, subs) => tplSizes += subs.size; super.traverse(pat)
          case _ => super.traverse(pat)
        }

        override def traverse(tpe: s.Type): Unit = tpe match {
          case s.TupleType(tps) => tplSizes += tps.size; super.traverse(tpe)
          case s.SigmaType(params, _) => tplSizes += params.size + 1; super.traverse(tpe)
          case s.FunctionType(from, _) => funSizes += from.size; super.traverse(tpe)
          case s.PiType(params, _) => funSizes += params.size; super.traverse(tpe)
          case s.BVType(signed, size) => bvSizes += (signed -> size); super.traverse(tpe)
          case s.FPType(exponent, significand) => fpSizes += (exponent -> significand); super.traverse(tpe)
          case _ => super.traverse(tpe)
        }

        override def traverse(expr: s.Expr): Unit = expr match {
          case s.Tuple(es) => tplSizes += es.size; super.traverse(expr)
          case s.Lambda(params, _) => funSizes += params.size; super.traverse(expr)
          case s.BVLiteral(signed, _, size) => bvSizes += (signed -> size); super.traverse(expr)
          case s.FPLiteral(exponent, significand, _) => fpSizes += (exponent -> significand); super.traverse(expr)
          case s.ArrayLength(_) => bvSizes += (true -> 32); super.traverse(expr)
          case _ => super.traverse(expr)
        }
      }

      symbols.functions.values.foreach(traverser.traverse)

      (tplSizes, funSizes, bvSizes, fpSizes)
    }

    /** The hierarchies whose values are encoded by sorts of their own instead of `Object`, by class, as the
     *  representative of the roots of the hierarchy.
     *
     *  The roots of the hierarchy of a class are the roots it extends that were sealed in the program, or the
     *  root of its first parents if it extends none (an open root, see [[methods.Sealing]]). The other roots it
     *  extends are markers, which stay encoded by `Object` with all their classes. The roots that a class shares
     *  are in the same hierarchy. A hierarchy has its own sort when its roots are abstract, and its classes with
     *  children are sealed. Conversions to `Any` (and to markers) box the values of a hierarchy into `Object`. */
    private lazy val hierarchies: Map[Identifier, Identifier] = {
      def isOpen(id: Identifier) = symbols.getClass(id).flags contains s.IsOpen
      def allRoots(cd: s.ClassDef): Seq[Identifier] =
        (cd +: cd.ancestors.map(_.cd)).filter(_.parents.isEmpty).map(_.id).distinct
      def firstRoot(cd: s.ClassDef): Identifier = cd.parents.headOption match {
        case Some(ct) => firstRoot(symbols.getClass(ct.id))
        case None => cd.id
      }
      def classRoots(cd: s.ClassDef): Seq[Identifier] = allRoots(cd).filterNot(isOpen) match {
        case Seq() => Seq(firstRoot(cd))
        case rs => rs
      }

      val classes = symbols.classes.values.toSeq
      val markers = classes.flatMap(cd => allRoots(cd).filterNot(classRoots(cd).contains)).toOrderedSet

      // The roots that a class shares are in the same hierarchy
      val parent = MutableOrderedMap.empty[Identifier, Identifier]
      def find(id: Identifier): Identifier = parent.get(id) match {
        case Some(p) if p != id => val r = find(p); parent(id) = r; r
        case _ => id
      }
      for (cd <- classes; rs = classRoots(cd); r <- rs.drop(1)) {
        val (r1, r2) = (find(rs.head), find(r))
        if (r1 != r2) parent(r2) = r1
      }

      val roots = classes.filter(_.parents.isEmpty).map(_.id)
      roots.orderedGroupBy(find).values.toSeq.flatMap { rs =>
        val members = rs.flatMap(r => symbols.getClass(r) +: symbols.getClass(r).descendants).distinct
        val eligible = rs.forall { r =>
            val rcd = symbols.getClass(r)
            !markers(r) && (rcd.flags contains s.IsAbstract) && (rcd.flags contains s.IsSealed)
          } && members.forall { cd =>
            cd.typeMembers.isEmpty &&
            (cd.children.isEmpty || (cd.flags contains s.IsSealed)) &&
            !(cd.flags contains s.IsExtensible)
          }
        if (eligible) {
          val rep = rs.minBy(_.globalId)
          members.map(_.id -> rep)
        } else Seq.empty
      }.toOrderedMap
    }

    /** The representative root of the hierarchy of class `id`, when the hierarchy has its own sort. */
    def hierarchyOf(id: Identifier): Option[Identifier] = hierarchies.get(id)

    /** The roots of the hierarchies whose sorts keep the type parameters of their root, instead of erasing them.
     *  The values of these sorts keep the type arguments of their classes, so that a field of a type argument
     *  holds a value of that type rather than an `Object` (which would make `Object` appear in negative
     *  positions of its own sorts as soon as a function of a type argument is a field, see
     *  `TypeChecker.checkPositivity`). This needs the classes of the hierarchy to have the type parameters of its
     *  single root, in order and without variance or bounds, and to extend their parents at their own type
     *  parameters, and that the classes of parametric hierarchies they mention have type parameters as type
     *  arguments (their type tests then only depend on their constructors). */
    private lazy val parametricRoots: Set[Identifier] = {
      val members = hierarchies.toSeq.orderedGroupMap(_._2)(p => symbols.getClass(p._1))
      def plain(cd: s.ClassDef) = cd.tparams.forall(tpd =>
        !tpd.flags.exists { case s.Variance(_) | s.Bounds(_, _) => true case _ => false })
      val candidates = members.collect {
        case (root, cds) if {
          val rcd = symbols.getClass(root)
          rcd.tparams.nonEmpty && cds.filter(_.parents.isEmpty).map(_.id) == Seq(root) && cds.forall { cd =>
            cd.tparams.size == rcd.tparams.size && plain(cd) && classInvariant(cd).isEmpty &&
            cd.parents.forall(ct => hierarchyOf(ct.id) != Some(root) || ct.tps == cd.typeArgs)
          }
        } => root
      }.toOrderedSet
      candidates.filter { root =>
        members(root).forall(_.fields.forall(vd => !s.typeOps.exists {
          case s.ClassType(id, tps) =>
            hierarchyOf(id).exists(candidates) && !tps.forall(_.isInstanceOf[s.TypeParameter])
          case _ => false
        } (vd.tpe)))
      }
    }

    /** Whether the sort of the hierarchy of `root` keeps the type parameters of `root` (see `parametricRoots`). */
    def isParametric(root: Identifier): Boolean = parametricRoots(root)

    /** The type parameters of the sort of the hierarchy of `root`, which are those of `root` if parametric. */
    private def hierarchyTparams(root: Identifier): Seq[t.TypeParameter] =
      if (isParametric(root)) symbols.getClass(root).typeArgs.map(tp => emptyScope.transform(tp).asInstanceOf[t.TypeParameter])
      else Seq()

    /** The type of the encoded values of class `id`, without the refinement of their type test. */
    def encodedClass(id: Identifier): t.Type = hierarchyOf(id) match {
      case Some(root) => hierarchy(root, boxedArgs(root)(using this))
      case None => ref
    }

    private def constructor(cd: s.ClassDef, sort: Identifier): t.ADTConstructor = {
      val anys = cd.typeArgs.map(tp => s.AnyType().copiedFrom(tp))
      // Fields whose types mention type parameters of the class aren't refined by their type tests: the type
      // test of the class already covers them, and refinements of the fields of a sort are unrolled for every
      // value of the sort. The type test of the class skips the other fields, which keep their refinements.
      val fields = (cd.fields zip sortFields(cd.typed(anys).fields.map(emptyScope.transform))).map { case (field, vd) =>
        vd.tpe match {
          case t.RefinementType(v, t.Annotated(_, Seq(t.DropConjunct)))
              if s.typeOps.typeParamsOf(field.tpe).exists(cd.typeArgs.contains) =>
            vd.copy(tpe = v.tpe).copiedFrom(vd)
          case _ => vd
        }
      }
      new t.ADTConstructor(cd.id, sort, fields).copiedFrom(cd)
    }

    private val concreteClasses = symbols.classes.values.toSeq.sortBy(_.id).filterNot(_.flags contains s.IsAbstract)

    val placeholders = concreteClasses.filter(_.flags contains s.IsPlaceholder)

    // The classes encoded by constructors of their own, as the placeholders are encoded by unknown objects
    private val constructed = concreteClasses.filterNot(_.flags contains s.IsPlaceholder)

    private val hierarchyRoots: Seq[Identifier] = concreteClasses.flatMap(cd => hierarchyOf(cd.id)).distinct

    private val unknownRoots: Set[Identifier] = placeholders.flatMap(cd => hierarchyOf(cd.id)).toOrderedSet

    /** Whether the sort of the hierarchy of `root` has unknown objects, the members of its placeholders. */
    def hasUnknowns(root: Identifier): Boolean = unknownRoots(root)

    private val unknownClasses: Set[Identifier] =
      placeholders.flatMap(cd => cd.ancestors(using symbols).map(_.id) :+ cd.id).toOrderedSet

    /** Whether the values of class `id` may be unknown objects, the members of the placeholders it has. */
    def mayBeUnknown(id: Identifier): Boolean = unknownClasses(id)

    private def classInvariant(cd: s.ClassDef): Option[Identifier] =
      cd.flags.collectFirst { case s.HasADTInvariant(id) => id }

    private def invariantClasses(root: Identifier): Seq[s.ClassDef] =
      symbols.classes.values.toSeq.filter(cd => hierarchyOf(cd.id) == Some(root) && classInvariant(cd).isDefined)

    private def hasInvariant(root: Identifier): Boolean = invariantClasses(root).nonEmpty

    /** Whether `x`, a value of the sort of the hierarchy of `root`, isn't an unknown object that is a member
     *  of none of its placeholders. (The type of the root says so, rather than the invariant of the sort,
     *  which costs more to some solvers.) */
    def knownBody(root: Identifier, x: t.Variable): t.Expr =
      t.Implies((x `is` hierarchyExt(root)).copiedFrom(x), t.orJoin(placeholders
        .filter(cd => hierarchyOf(cd.id) == Some(root))
        .map(cd => selectField(x, x.tpe, memberField(root -> cd.id))))).copiedFrom(x)

    def hierarchyKnown: Seq[t.FunDef] = hierarchyRoots.filter(hasUnknowns).map { root =>
      val tparams = hierarchyTparams(root)
      val p = t.ValDef.fresh("x", hierarchy(root, tparams)).copiedFrom(symbols.getClass(root))
      new t.FunDef(hierarchyKnownID(root), tparams.map(t.TypeParameterDef(_)), Seq(p), t.BooleanType(),
        knownBody(root, p.toVariable),
        Seq(t.Synthetic, t.DropVCs)).copiedFrom(symbols.getClass(root))
    }

    /** The invariant of the sort of the hierarchy of `root`: the invariants of the classes of its values. */
    def hierarchyInvariants: Seq[t.FunDef] = hierarchyRoots.filter(hasInvariant).map { root =>
      val rcd = symbols.getClass(root)
      val x = s.ValDef.fresh("x", erased(s.ClassType(root, rcd.typeArgs).copiedFrom(rcd))).copiedFrom(rcd)
      val body = s.andJoin(invariantClasses(root).map { cd =>
        val ct = erased(s.ClassType(cd.id, cd.typeArgs).copiedFrom(cd))
        val inv = symbols.getFunction(classInvariant(cd).get)
        s.Implies(
          s.IsInstanceOf(x.toVariable, ct).copiedFrom(cd),
          s.FunctionInvocation(inv.id, inv.tparams.map(tp => s.AnyType().copiedFrom(tp)),
            Seq(s.AsInstanceOf(x.toVariable, ct).copiedFrom(cd))).copiedFrom(cd)
        ).copiedFrom(cd)
      })
      val p = t.ValDef.fresh("x", hierarchy(root)).copiedFrom(rcd)
      new t.FunDef(hierarchyInvID(root), Seq(), Seq(p), t.BooleanType(),
        t.Let(emptyScope.transform(x), p.toVariable, emptyScope.transform(body, s.BooleanType())).copiedFrom(rcd),
        Seq(t.Synthetic, t.DropVCs)
      ).copiedFrom(rcd)
    }

    // The constructor of class `cd` in the sort of parametric hierarchy `root`, at the type parameters of `root`
    private def parametricConstructor(cd: s.ClassDef, root: Identifier): t.ADTConstructor = {
      val rcd = symbols.getClass(root)
      new t.ADTConstructor(cd.id, hierarchyID(root),
        sortFields(cd.typed(rcd.typeArgs).fields.map(emptyScope.transform))).copiedFrom(cd)
    }

    val hierarchySorts: Seq[t.ADTSort] = hierarchyRoots.map { root =>
      val rcd = symbols.getClass(root)
      new t.ADTSort(hierarchyID(root), hierarchyTparams(root).map(t.TypeParameterDef(_)),
        constructed.filter(cd => hierarchyOf(cd.id) == Some(root)).map(cd =>
          if (isParametric(root)) parametricConstructor(cd, root) else constructor(cd, hierarchyID(root))) ++
        (if (hasUnknowns(root))
          Seq(new t.ADTConstructor(hierarchyExt(root), hierarchyID(root), unknownFields(Some(root))(using this)))
        else Seq()),
        Seq(t.Synthetic) ++
          (if (hasInvariant(root)) Seq(t.HasADTInvariant(hierarchyInvID(root))) else Seq())
      ).copiedFrom(rcd)
    }

    val refSort = new t.ADTSort(refID, Seq(),
      constructed.filter(cd => hierarchyOf(cd.id).isEmpty).map(constructor(_, refID)) ++
      hierarchyRoots.map { root =>
        new t.ADTConstructor(hierarchyBox(root), refID,
          Seq(t.ValDef(hierarchyValue(root), hierarchy(root, boxedArgs(root)(using this)))))
      } ++ symbols.sorts.values.toSeq.sortBy(_.id).map { sort =>
        new t.ADTConstructor(adt(sort.id), refID, Seq(t.ValDef(
          adtValue(sort.id),
          t.ADTType(sort.id, sort.typeArgs.map(tp => ref.copiedFrom(tp))).copiedFrom(sort)
        ).copiedFrom(sort))).copiedFrom(sort)
      } ++ funSizes.map { i =>
        new t.ADTConstructor(fun(i), refID, Seq(t.ValDef(funValue(i), t.FunctionType((1 to i).map(_ => ref), ref))))
      } ++ tplSizes.map { i =>
        new t.ADTConstructor(tpl(i), refID, Seq(t.ValDef(tplValue(i), t.TupleType((1 to i).map(_ => ref)))))
      } ++ bvSizes.map { case ss @ (signed, size) =>
        new t.ADTConstructor(bv(ss), refID, Seq(t.ValDef(bvValue(ss), t.BVType(signed, size))))
      } ++ fpSizes.map { case es @ (exponent, significand) =>
        new t.ADTConstructor(fp(es), refID, Seq(t.ValDef(fpValue(es), t.FPType(exponent, significand))))
      } ++ Seq(
        new t.ADTConstructor(int,  refID, Seq(t.ValDef(intValue,  t.IntegerType()))),
        new t.ADTConstructor(bool, refID, Seq(t.ValDef(boolValue, t.BooleanType()))),
        new t.ADTConstructor(char, refID, Seq(t.ValDef(charValue, t.CharType()))),
        new t.ADTConstructor(real, refID, Seq(t.ValDef(realValue, t.RealType()))),
        new t.ADTConstructor(str,  refID, Seq(t.ValDef(strValue,  t.StringType()))),
        new t.ADTConstructor(arr,  refID, Seq(t.ValDef(arrValue,  t.ArrayType(ref)))),
        new t.ADTConstructor(set,  refID, Seq(t.ValDef(setValue,  t.SetType(ref)))),
        new t.ADTConstructor(bag,  refID, Seq(t.ValDef(bagValue,  t.BagType(ref)))),
        new t.ADTConstructor(map,  refID, Seq(t.ValDef(mapValue,  t.MapType(ref, ref)))),
        new t.ADTConstructor(unit, refID, Seq()),
        new t.ADTConstructor(open, refID, unknownFields(None)(using this))
      ), Seq(t.Synthetic))

    def transform(fd: s.FunDef): t.FunDef = emptyScope.transform(fd)

    def transform(sort: s.ADTSort): t.ADTSort = sortFields(emptyScope.transform(sort))

    def functions: Seq[t.FunDef] =
      symbols.classes.keys.toSeq.flatMap(id => Seq(classInstance(id)(using this), classUnapply(id)(using this))) ++
      symbols.sorts.keySet.flatMap(id => Seq(sortInstance(id)(using this), sortConvert(id)(using this))) ++
      OptionSort.functions ++ hierarchyInvariants ++ hierarchyKnown ++ Seq(unapplyAny(using this), box, unbox)

    private def box: t.FunDef = {
      val tp = t.TypeParameter.fresh("T")
      // An uninterpreted function of `x` (see `InoxEncoder`)
      new t.FunDef(boxID, Seq(t.TypeParameterDef(tp)), Seq("x" :: tp), ref,
        t.Choose("res" :: ref, t.BooleanLiteral(true)), Seq(t.Synthetic, t.DropVCs))
    }

    private def unbox: t.FunDef = {
      val tp = t.TypeParameter.fresh("T")
      new t.FunDef(unboxID, Seq(t.TypeParameterDef(tp)), Seq("x" :: ref), tp,
        t.Choose("res" :: tp, t.BooleanLiteral(true)), Seq(t.Synthetic, t.DropVCs))
    }

    def sorts: Seq[t.ADTSort] =
      OptionSort.sorts ++ hierarchySorts :+ refSort

    /** Duplicate function [[encoded]] that was derived from [[original]] into
     *  another function without the reified type parameters and an empty body.
     *  The post of [[encoded]] is then modified to assert that its result
     *  is equals to the result of this new function, when applied
     *  to (non-type args) parameters. This allows the solver to deduce that the
     *  reified type parameters themselves do not influence the result of a call
     *  to [[encoded]], something that is needed eg., in the presence of GADTs where
     *  equivalent calls to the same method via both the top-level dispatcher,
     *  and a concrete implementation can carry different reified type parameters.
     */
    def createTypeArgsElimWitness(encoded: t.FunDef, original: s.FunDef): Seq[t.FunDef] = {
      def dropRefinements(tpe: t.Type): t.Type = {
        t.typeOps.preMap {
          // The base type may itself be a refinement, which `preMap` doesn't traverse
          case t.RefinementType(base, _) => Some(dropRefinements(base.tpe))
          case _ => None
        } (tpe)
      }

      val reifiedTypeArgsCount = encoded.params.size - original.params.size
      assert(reifiedTypeArgsCount > 0)

      val elimParams = encoded.params
        .drop(reifiedTypeArgsCount)
        .map(vd => vd.copy(tpe = dropRefinements(vd.tpe)))

      val eliminated = t.exprOps.freshenSignature(new t.FunDef(
        original.id.freshen,
        encoded.tparams,
        elimParams,
        dropRefinements(encoded.returnType),
        t.NoTree(dropRefinements(encoded.returnType)),
        Seq(t.Derived(Some(original.id)))
      ).copiedFrom(encoded))

      val specced = t.exprOps.BodyWithSpecs(encoded.fullBody)
      val (vd, post) = specced.getSpec(t.exprOps.PostconditionKind) match {
        case Some(t.exprOps.Postcondition(Lambda(Seq(vd), post))) => (vd, post)
        case Some(t.exprOps.Postcondition(l @ Lambda(_, _))) =>
          sys.error(s"Unexpected number of params for postcondition lambda: $l")
        case None => (
          t.ValDef.fresh("res", encoded.returnType),
          t.BooleanLiteral(true).copiedFrom(encoded.fullBody)
        )
      }

      val newPostLambda = t.Lambda(Seq(vd),
        t.and(
          post,
          t.Annotated(
            t.Equals(
              vd.toVariable.copiedFrom(post),
              t.FunctionInvocation(
                eliminated.id,
                encoded.tparams.map(_.tp),
                encoded.params.drop(reifiedTypeArgsCount).map(_.toVariable.copiedFrom(post))
              ).copiedFrom(post)
            ).copiedFrom(post),
            Seq(t.DropConjunct)
          ).copiedFrom(post)
        )
      )
      val newPost = t.exprOps.Postcondition(newPostLambda).setPos(post.getPos)

      val newBody = specced.withSpec(newPost).reconstructed
      Seq(encoded.copy(fullBody = newBody), eliminated)
    }
  }

  override protected def extractSymbols(context: TransformerContext, symbols: s.Symbols): (t.Symbols, OOAllSummaries) = {
    val (exSyms, summary) = super.extractSymbols(context, symbols)
    val synthetic = context.functions
    // The definitions of conversions and codes may use more conversions and codes
    val sorts = exSyms.sorts.values ++ context.sorts
    var convs = sortFunDefinitions(exSyms.functions.values ++ synthetic, OrderedSet.empty)(using context)
    var (codeSort, isOf) = codeDefinitions(exSyms.functions.values ++ synthetic ++ convs, sorts)(using context)
    var more = sortFunDefinitions(Seq(isOf), convs.map(_.id).toOrderedSet)(using context)
    while (more.nonEmpty) {
      convs ++= more
      val (newSort, newIsOf) = codeDefinitions(exSyms.functions.values ++ synthetic ++ convs, sorts)(using context)
      codeSort = newSort
      isOf = newIsOf
      more = sortFunDefinitions(Seq(isOf), convs.map(_.id).toOrderedSet)(using context)
    }
    val newSymbols = exSyms
      .withFunctions(synthetic ++ convs :+ isOf)
      .withSorts(context.sorts :+ codeSort)

    // newSymbols.ensureWellFormed

    val dependencies: Set[Identifier] = {
      // The dependencies of a definition that is already a dependency are already included
      var deps: Set[Identifier] = OrderedSet.empty
      for (id <- symbols.functions.keySet ++ symbols.sorts.keySet if !deps(id)) {
        deps = deps ++ newSymbols.dependencies(id) + id
      }
      // The invariants of the sorts of hierarchies (see `TransformerContext.hierarchyInvariants`)
      deps ++ newSymbols.sorts.values.filter(sort => deps(sort.id))
        .flatMap(_.flags.collect { case t.HasADTInvariant(id) if !deps(id) => id })
        .flatMap(id => newSymbols.dependencies(id) + id)
    }

    val independentSymbols = t.NoSymbols
      .withFunctions(newSymbols.functions.values.toSeq.filter(fd => dependencies(fd.id)))
      .withSorts(newSymbols.sorts.values.toSeq.filter(sort => dependencies(sort.id)))

    // independentSymbols.ensureWellFormed

    val constructors: Set[Identifier] = {
      import independentSymbols.{given, _}

      // Only the constructors of `ref` and their fields can match, so the traverser checks those before
      // computing the type of an expression, which would type the whole program in this new symbol table.
      val refConstructors: Set[Identifier] = context.refSort.constructors.map(_.id).toOrderedSet
      val fieldConstructors: LookupMap[Identifier, Identifier] =
        LookupMap.from(context.refSort.constructors.flatMap(cons => cons.fields.map(_.id -> cons.id)).reverse)
      def isRef(e: t.Expr): Boolean = e.getType match {
        case t.ADTType(`refID`, _) => true
        case _ => false
      }

      var constructors: Set[Identifier] = OrderedSet.empty
      val traverser = new t.ConcreteStainlessSelfTreeTraverser {
        override def traverse(expr: t.Expr): Unit = expr match {
          case t.ADT(id, _, _) if refConstructors(id) && isRef(expr) => constructors += id; super.traverse(expr)
          case t.IsConstructor(e, id) if refConstructors(id) && isRef(e) => constructors += id; super.traverse(expr)
          case t.ADTSelector(e, id) if fieldConstructors.contains(id) && isRef(e) =>
            constructors += fieldConstructors(id)
            super.traverse(expr)
          case _ => super.traverse(expr)
        }

        override def traverse(pat: t.Pattern): Unit = pat match {
          case t.ADTPattern(_, id, _, _) if getConstructor(id).sort == refID => constructors += id; super.traverse(pat)
          case _ => super.traverse(pat)
        }
      }

      independentSymbols.functions.values.foreach(traverser.traverse)
      independentSymbols.sorts.values.foreach(traverser.traverse)
      constructors
    }

    val result = t.NoSymbols
      .withFunctions(independentSymbols.functions.values.toSeq)
      .withSorts(independentSymbols.sorts.values.toSeq)
      .withSorts(Seq(new t.ADTSort(refID, Seq(), // overrides refSort in `independentSymbols.sorts`
        context.refSort.constructors.filter(cons => cons.id == open || constructors(cons.id)),
        context.refSort.flags)
      ))

    // result.ensureWellFormed
    (result, summary)
  }

  // The computation of which type parameters must be rewritten considers all
  // dependencies, so we use a dependency cache for function transformations
  override protected val funCache = new ExtractionCache[s.FunDef, (FunctionResult, FunctionSummary)]({
    (fd, context) => getDependencyKey(fd.id)(using context.symbols)
  })

  // Sort transformations are straightforward and can be simply cached
  override protected val sortCache = new SimpleCache[s.ADTSort, (SortResult, SortSummary)]

  // Classes are simply dropped by this phase, so any cache is valid here
  override protected val classCache = new SimpleCache[s.ClassDef, (ClassResult, ClassSummary)]

  // Type definitions are simply dropped by this phase, so any cache is valid here
  override protected val typeDefCache = new SimpleCache[s.TypeDef, (TypeDefResult, TypeDefResult)]

  enum FunctionSummary {
    case Transformed(fid: Identifier)
    case Untransformed(fid: Identifier)
  }

  override protected def extractFunction(context: TransformerContext, fd: s.FunDef): (Seq[t.FunDef], FunctionSummary) = {
    val encoded = context.transform(fd)

    // If function has gained new parameters for reifed types,
    // we create a dummy version of it without any type arguments
    // as a witness that type arguments do not influence the result
    // of the computation of its invocation.
    if (encoded.params.size > fd.params.size) {
      (context.createTypeArgsElimWitness(encoded, fd), FunctionSummary.Transformed(fd.id))
    } else {
      val unchanged = encoded.id == fd.id && encoded.tparams == fd.tparams && encoded.params == fd.params &&
        encoded.returnType == fd.returnType && encoded.flags == fd.flags && encoded.fullBody == fd.fullBody
      val summary = if (unchanged) FunctionSummary.Untransformed(fd.id) else FunctionSummary.Transformed(fd.id)
      (Seq(encoded), summary)
    }
  }

  enum SortSummary {
    case Transformed(sid: Identifier)
    case Untransformed(sid: Identifier)
  }
  override protected def extractSort(context: TransformerContext, sort: s.ADTSort): (t.ADTSort, SortSummary) = {
    val encoded = context.transform(sort)
    val unchanged = encoded.id == sort.id && encoded.tparams == sort.tparams
      && encoded.flags == sort.flags && encoded.constructors == sort.constructors
    val summary = if (unchanged) SortSummary.Untransformed(sort.id) else SortSummary.Transformed(sort.id)
    (encoded, summary)
  }

  // Classes are simply dropped by this extraction phase
  override protected type ClassResult = Unit
  override protected type ClassSummary = Identifier // To record that the Class went through TypeEncoding
  override protected def extractClass(context: TransformerContext, cd: s.ClassDef): (ClassResult, ClassSummary) = ((), cd.id)
  override protected def registerClasses(symbols: t.Symbols, classes: Seq[Unit]): t.Symbols = symbols

  // Type definitions are simply dropped by this extraction phase
  override protected type TypeDefResult = Unit
  override protected type TypeDefSummary = Unit
  override protected def extractTypeDef(context: TransformerContext, cd: s.TypeDef): (TypeDefResult, TypeDefSummary) = ((), ())
  override protected def registerTypeDefs(symbols: t.Symbols, typeDefs: Seq[Unit]): t.Symbols = symbols

  override protected def combineSummaries(summaries: AllSummaries): ExtractionSummary = {
    val (fns, sorts, classes) = summaries match {
      case s: OOAllSummaries => (s.fnsSummary, s.sortsSummary, s.classesSummaries)
      case s: AllSummaries => (s.fnsSummary, s.sortsSummary, Seq.empty)
    }
    val affectedFns = fns.collect { case FunctionSummary.Transformed(fid) => fid }.toOrderedSet
    val affectedSorts = sorts.collect { case SortSummary.Transformed(sid) => sid }.toOrderedSet
    ExtractionSummary.Leaf(TypeEncoding)(TypeEncoding.SummaryData(affectedFns, affectedSorts, classes.toOrderedSet))
  }
}

object TypeEncoding extends ExtractionPipelineCreator {
  case class SummaryData(affectedFns: Set[Identifier] = OrderedSet.empty, affectedSorts: Set[Identifier] = OrderedSet.empty, classes: Set[Identifier] = OrderedSet.empty) {
    def ++(other: SummaryData): SummaryData =
      SummaryData(affectedFns ++ other.affectedFns, affectedSorts ++ other.affectedSorts, classes ++ other.classes)
    def hasRun: Boolean = affectedFns.nonEmpty || affectedSorts.nonEmpty || classes.nonEmpty
  }
  override val name: String = "TypeEncoding"

  def apply(ts: Trees, tt: Trees)(using inox.Context): ExtractionPipeline {
    val s: ts.type
    val t: tt.type
  } = {
    class Impl(override val s: ts.type, override val t: tt.type) extends TypeEncoding(s, t)
    new Impl(ts, tt)
  }
}
