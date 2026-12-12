/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package genc
package phases

import inox.collections.*

import scala.collection.mutable.{LinkedHashSet, ListBuffer}

import extraction._
import extraction.throwing. { trees => tt }
import tt._

import inox.utils.{NoPosition, Position}

import ExtraOps._

import ir.{ PrimitiveTypes => PT, Literals => L, Operators => O }
import ir.IRs.{ CIR }
import ir.Renamer

import scala.collection.mutable.{ Map => MutableMap, Set => MutableSet }

/*
 * This phase takes symbols and the function context database (FunCtxDB)
 * and produces an equivalent program expressed in the intermediate representation without generic types (CIR).
 *
 * NOTE This phase also rejects fragment of Scala that are not supported by GenC, such as returning
 *      or copying arrays, constructing a case class with mutable fields from function arguments,
 *      the >> operator, some forms of membership tests, the unapply pattern matching construct,
 *      and more.
 */
class Scala2IRPhase(val arrayLengthsMap: Map[Identifier, Int])
                   (using override val context: inox.Context) extends LeonPipeline[(Symbols, FunCtxDB), CIR.Prog](context) {
  val name = "Scala to IR converter"

  given givenDebugSection: DebugSectionGenC.type = DebugSectionGenC

  def run(input: (Symbols, FunCtxDB)): CIR.Prog = {
    val (syms, ctxDB) = input

    val impl = new S2IRImpl(tt, tt, ctxDB, syms, arrayLengthsMap)
    impl.run()

    // The translation gives the definitions provisional identifiers. Their C names are chosen here, once
    // the whole program is known (see `S2IRImpl.names`).
    val names = impl.names()

    // Sort functions and classes by their (unique) name so that the IR — and therefore the
    // generated C — is deterministic. `funResults`/`classResults` are mutable maps whose
    // `values` iteration order is not stable across JVM runs; leaving it unsorted makes
    // downstream output (e.g. fresh-variable numbering in the Normaliser, which shares a
    // counter across functions, and datatype declaration order in IR2C) non-deterministic.
    val classes = impl.classResults.filter { case ((ct, _), _) => !isGlobal(ct)(using syms) }.values.toList
    val prog = CIR.Prog(
      impl.declResults.toList,
      impl.funResults.values.toList.sortBy(fd => names(fd.id)),
      classes.sortBy(cd => names(cd.id)),
    )
    new Renamer(id => names.getOrElse(id, impl.unnamed(id)))(prog)
  }
}

private class S2IRImpl(override val s: tt.type,
                       override val t: tt.type,
                       val ctxDB: FunCtxDB,
                       val syms: Symbols,
                       arrayLengthsMap: Map[Identifier, Int])
                      (using override val context: inox.Context)
  extends extraction.imperative.EffectsAnalyzer
     with GlobalStateChecker
     with IdentityFunctions
     with IdentitySorts
     with oo.IdentityClasses
     with oo.IdentityTypeDefs
     with oo.NoSummaryPhase { self =>

  import syms.given
  val symbols = syms
  override val printerOpts: tt.PrinterOptions = tt.PrinterOptions.fromSymbols(syms, context)
  given givenPrinterOpts: tt.PrinterOptions = printerOpts

  import context._
  import typeOps._

  given givenDebugSection: DebugSectionGenC.type = DebugSectionGenC

  type TransformerContext = EffectsAnalysis
  val analysis = {
    class AnalysisImpl(override val symbols: syms.type) extends EffectsAnalysis
    new AnalysisImpl(syms)
  }
  def getContext(sym: Symbols) = analysis

  /****************************************************************************************************
   *                                                       Entry point of conversion                  *
   ****************************************************************************************************/

  def run(): Unit = {
    checkGlobalUsage()

    // Start the transformation from `@cCode.export` (and `@cCode.global`) functions and classes.
    // Iterate in a deterministic (id-sorted) order: the order in which `val`s and global fields
    // get registered is the order of the global declarations in the generated C.
    for (fd <- symbols.functions.values.toSeq.sortBy(_.id) if fd.isExported || fd.flags.exists(_.name == "cCode.define")) {
      if (fd.isVal)
        registerVal(fd)
      else
        rec(Outer(fd), Seq())(using OrderedMap.empty, emptyEnv(fd.isExported))
    }

    for (cd <- symbols.classes.values.toSeq.sortBy(_.id) if cd.isExported || cd.isGlobal)
      rec(cd.typed.toType)(using OrderedMap.empty)
  }

  /****************************************************************************************************
   *                                                       Caches                                     *
   ****************************************************************************************************/

  val declResults = new scala.collection.mutable.ListBuffer[(CIR.Decl, Seq[DeclarationMode])]()

  // For functions, we associate each TypedFunDef to a CIR.FunDef for each "type context" (TypeMapping).
  // This is very important for (non-generic) functions nested in a generic function because for N
  // instantiation of the outer function we have only one TypedFunDef for the inner function.
  val funResults = MutableOrderedMap[(FunAbstraction, Seq[Type], TypeMapping), CIR.FunDef]()

  // The `classResults` might be queried with a generic class type, which is why we keep the concrete
  // type mapping in the cache key
  val classResults = MutableOrderedMap[(ClassType, TypeMapping), CIR.ClassDef]()
  val classResultsById = MutableOrderedMap[CIR.Id, CIR.ClassDef]()
  val tupleResultsById = MutableOrderedMap[CIR.Id, CIR.ClassDef]()



  /****************************************************************************************************
   *                                                       Helper functions                           *
   ****************************************************************************************************/
  // When converting expressions, we keep track of the variable in scope to build Bindings
  // Also, the identifier might not have the correct type (e.g. when generic). We therefore
  // need an external *concrete* type.
  private case class Env(
    bindings: Map[(ValDef, Type), CIR.ValDef],
    lfds: Map[Identifier, LocalFunDef],
    lfdOwners: Map[Identifier, Seq[String]], // for each local function, the path of the function that defines it
    path: Seq[String], // the names of the definitions that enclose the function being converted, and its name
    inExported: Boolean, // true when we're inside an exported function
    inGlobalInit: Boolean, // true when converting the initial value of a global declaration
    inHeaderInit: Boolean, // true when the value of that global declaration is given in the header file
    localNames: Scope
  )

  // Keep track of generic to concrete type mapping
  private type TypeMapping = Map[TypeParameter, Type]

  private def emptyEnv(inExported: Boolean = false, inGlobalInit: Boolean = false, inHeaderInit: Boolean = false): Env =
    Env(
      OrderedMap.empty, OrderedMap.empty, OrderedMap.empty, Seq.empty,
      inExported, inGlobalInit, inHeaderInit, newScope(ofVariables = true)
    )

  // Here, when contexts are translated, there might remain some generic types. We use `tm` to make them disapear.
  private def convertVarInfoToArg(vi: VarInfo)(using tm: TypeMapping, names: Scope) =
    CIR.ValDef(names(vi.vd.id), rec(vi.typ), vi.isVar)
  private def convertVarInfoToParam(vi: VarInfo)(using env: Env, tm: TypeMapping) = {
    val typ = instantiateType(vi.typ, tm)
    CIR.Binding(env.bindings(vi.vd, typ))
  }

  def flagsToModes(flags: Seq[Flag]): Seq[DeclarationMode] = flags.flatMap {
    case flag if flag.name == "cCode.static" => Some(Static)
    case flag if flag.name == "cCode.volatile" => Some(Volatile)
    case flag if flag.name == "cCode.define" => Some(Define)
    case flag if flag.name == "cCode.export" => Some(Export)
    case flag if flag.name == "cCode.drop" => Some(External)
    case Ghost => Some(External)
    case _ => None
  }

  /** Adds the `Const` mode to the declaration `modes` of an immutable global (i.e., not a `var` and
    * not of a mutable type), unless it is translated to a macro or is not declared at all.
    */
  private def withConst(vd: CIR.ValDef, modes: Seq[DeclarationMode]): Seq[DeclarationMode] =
    if (vd.isMutable || modes.exists(m => m == Const || m == Define || m == External)) modes
    else modes :+ Const

  /** Declaration modes of a top-level `val`: `static const` in the generated C file, unless it is
    * exported, in which case it is defined in the header file instead (see `CPrinter`).
    */
  private def valModes(vd: CIR.ValDef, flags: Seq[Flag]): Seq[DeclarationMode] = {
    val modes = withConst(vd, flagsToModes(flags))
    if (modes.contains(Const) && !modes.contains(Export) && !modes.contains(Static)) modes :+ Static
    else modes
  }

  /** The `val`s whose value is being translated, innermost first. */
  private var valsInProgress: List[FunDef] = Nil

  /** Translates the value of the `val` `fd` with `translate`, reporting an error if that value depends on
    * itself (which would otherwise make the inlining of constants loop).
    */
  private def translateValue[T](fd: FunDef)(translate: => T): T = {
    if (valsInProgress.contains(fd)) {
      val cycle = (fd :: valsInProgress.takeWhile(_ != fd).reverse) :+ fd
      reporter.fatalError(fd.getPos, s"Cyclic definition of constants: ${cycle.map(_.id.asString).mkString(" -> ")}")
    }
    valsInProgress = fd :: valsInProgress
    try translate finally valsInProgress = valsInProgress.tail
  }

  val registered = LinkedHashSet[FunDef]()
  def registerVal(fd: FunDef): Unit = {
    if (!registered(fd)) {
      registered += fd
      val vd = CIR.ValDef(buildId(fd), rec(fd.returnType)(using OrderedMap.empty), false)
      if (fd.isDropped) {
        checkDefinedTypes(vd.typ, fd.getPos)
        declResults += ((CIR.Decl(vd, None), flagsToModes(fd.flags)))
      } else {
        val modes = valModes(vd, fd.flags)
        if (modes.contains(Define)) checkDefinedTypes(vd.typ, fd.getPos) else checkDeclaredType(vd.typ, fd.getPos)
        val initEnv = emptyEnv(fd.isExported, inGlobalInit = true, inHeaderInit = isDefinedInHeader(modes))
        val init = translateValue(fd)(rec(fd.fullBody)(using initEnv, OrderedMap.empty))
        declResults += ((CIR.Decl(vd, Some(init)), modes))
      }
    }
  }

  // Extract the ValDef from the known one
  private def buildBinding(vd: ValDef)(using env: Env, tm: TypeMapping): CIR.Binding = {
    val typ = instantiateType(vd.tpe, tm)
    val newVD = env.bindings(vd, typ)
    CIR.Binding(newVD)
  }

  private def onlyZeroes(e: Expr, debug: Boolean = false): Boolean = e match {
    case BooleanLiteral(lit) => !lit
    case BVLiteral(_, bitset, _) => bitset.isEmpty
    case ClassConstructor(ct, args) =>
      val cd = syms.getClass(ct.id)
      cd.parents.isEmpty && cd.children.isEmpty && args.forall(onlyZeroes(_, debug))
    case FiniteArray(elems, _) => elems.forall(onlyZeroes(_, debug))
    case LargeArray(elems, default, size, _) =>
      // The size is not evaluated when the value is zero-filled
      analysis.effects(size).isEmpty && elems.values.forall(onlyZeroes(_, debug)) && onlyZeroes(default)
    case _ => false
  }

  /** Whether `typ` contains an array whose length no class invariant fixes. C represents such an array by a
    * pointer to its elements and its length, which zero-filling would turn into an empty array.
    */
  private def containsVariableLengthArray(typ: CIR.Type): Boolean = typ match {
    case CIR.ArrayType(_, None) => true
    case CIR.ArrayType(base, Some(_)) => containsVariableLengthArray(base)
    case CIR.ClassType(cd) => cd.fields exists { case (vd, _) => containsVariableLengthArray(vd.typ) }
    case _ => false
  }

  private def buildLet(x: ValDef, e: Expr, body: Expr, isVar: Boolean)
                      (using env: Env, tm: TypeMapping): CIR.Expr = {
    val tpe = rec(x.tpe)
    checkDeclaredType(tpe, x.getPos)
    if (isMutableFunctionPointer(tpe) && isVariableOrField(e))
      reporter.fatalError(x.getPos, "References to mutable classes with a single field of function type are not supported by GenC")
    val vd = CIR.ValDef(env.localNames(x.id), tpe, isVar)
    val newBindings = env.bindings + ((x, instantiateType(x.tpe, tm)) -> vd)

    // An array field whose length is fixed by a class invariant is part of the C struct, and can only be
    // initialised from within the struct literal, which GenC only does for static arrays of scalars. A value
    // that only contains zeroes is therefore built by zero-filling the variable, if its type contains arrays
    // and all their lengths are fixed (see `containsVariableLengthArray`). The sizes given to the arrays of the
    // value are then not evaluated: the class invariants give their lengths (see `onlyZeroes` for their effects).
    val decl: Seq[CIR.Expr] =
      if (onlyZeroes(e) && tpe.containsArray && !containsVariableLengthArray(tpe))
        Seq(
          CIR.Decl(vd, None),
          CIR.MemSet(CIR.Binding(vd), CIR.Lit(L.Int8Lit(0)), CIR.SizeOf(tpe))
        )
      else
        Seq(CIR.Decl(vd, Some(rec(e))))
    val rest = rec(body)(using env.copy(bindings = newBindings), tm)
    CIR.buildBlock(decl :+ rest)
  }

  /** The provisional identifier of the function `fa` for the type arguments `tps`, or for the types of `tm`
    * when it has no type parameters: a function nested in a generic function is translated once for each
    * instantiation of that function.
    */
  private def buildId(fa: FunAbstraction, tps: Seq[Type])(using tm: TypeMapping, env: Env): CIR.Id = fa match {
    case outer: Outer if outer.fd.isVal && tps.isEmpty =>
      buildId(outer.fd)

    case _ =>
      val types = if (tps.nonEmpty) concreteTypes(tps) else concreteTypes(tm.values.toSeq)
      val (path, isExported) = fa match {
        case Outer(fd) => (pathOf(fd.id), fd.isExported)
        case Inner(lfd) => (CNames.Path(lfd.id.name, env.lfdOwners(lfd.id)), false)
      }
      val keepsName = isExported || fa.noMangling || fa.isDropped
      globalId(("function", fa.id, types), path, types, keepsName, isDefined = !fa.isDropped, fa.getPos)
  }

  private def buildId(fd: FunDef): CIR.Id = {
    val keepsName = fd.isExported || fd.noMangling || fd.isDropped
    globalId(("value", fd.id), pathOf(fd.id), Seq.empty, keepsName, isDefined = !fd.isDropped, fd.getPos)
  }

  private def buildId(ct: ClassType)(using tm: TypeMapping): CIR.Id = {
    val cd = ct.tcd.cd
    val types =
      if (ct.tps.nonEmpty) concreteTypes(ct.tps)
      else if (cd.isGeneric) concreteTypes(tm.values.toSeq)
      else Seq.empty
    val keepsName = cd.isExported || cd.noMangling
    globalId(("type", cd.id, types), pathOf(cd.id), types, keepsName, isDefined = true, cd.getPos)
  }

  /** The provisional identifier of the class that represents the tuples of element types `bases`. */
  private def buildTupleId(bases: Seq[Type])(using TypeMapping): CIR.Id = {
    val types = concreteTypes(bases)
    globalId(("tuple", types), CNames.Path("Tuple", Seq.empty), types, keepsName = false, isDefined = true, NoPosition)
  }

  /** The source name of the definition `id` and those of the packages, objects and classes that enclose it. */
  private def pathOf(id: Identifier): CNames.Path = id match {
    case symbolId: ast.SymbolIdentifier =>
      // A definition at the top level of a file is in an object that the compiler adds, and that has no source name
      CNames.Path(id.name, symbolId.symbol.path.init filterNot { _.endsWith("$package") })
    case _ =>
      CNames.Path(id.name, Seq.empty)
  }

  /** The types `types` without the type parameters that `tm` instantiates. */
  private def concreteTypes(types: Seq[Type])(using tm: TypeMapping): Seq[Type] = {
    def concrete(typ: Type): Type = {
      val instantiated = instantiateType(typ, tm)
      if (instantiated == typ) typ else concrete(instantiated)
    }
    types filterNot { _ == Untyped } map concrete
  }

  /** The part of the name of a definition that stands for the type `typ` of its instantiation: the path of each
    * class, whose name is not chosen yet, and the names of the other types.
    */
  private def typeNames(typ: Type): Seq[CNames.Path | String] = typ match {
    case UnitType() => Seq("unit")
    case BooleanType() => Seq("bool")
    case BVType(true, 8) => Seq("int8")
    case BVType(true, 16) => Seq("int16")
    case BVType(true, 32) => Seq("int32")
    case BVType(true, 64) => Seq("int64")
    case BVType(false, 8) => Seq("uint8")
    case BVType(false, 16) => Seq("uint16")
    case BVType(false, 32) => Seq("uint32")
    case BVType(false, 64) => Seq("uint64")
    case CharType() => Seq("char")
    case StringType() => Seq("string")
    case ct: ClassType => pathOf(ct.tcd.id) +: (ct.tps filterNot { _ == Untyped } flatMap typeNames)
    case ArrayType(base) => "array" +: typeNames(base)
    case TupleType(bases) => "Tuple" +: (bases filterNot { _ == Untyped } flatMap typeNames)
    case FunctionType(from, to) => "function" +: ((from :+ to) flatMap typeNames)
    case Untyped => Seq("untyped")
    case t => reporter.fatalError(t.getPos, s"Cannot build GenC type name for ${t.asString}")
  }

  // Check validity of the operator
  //
  // NOTE the creation of equals functions for `==` is deferred to a later phase.
  private def checkOp(op: O.Operator, ops: Seq[CIR.Type], pos: Position): Unit = {
    assert(ops.nonEmpty)

    def check(b: Boolean) = if (!b) {
      reporter.fatalError(pos, s"Invalid use of operator $op with the given operands")
    }

    def isLogical: Boolean = ops forall { _.isLogical }
    def isIntegral: Boolean = ops forall { _.isIntegral }
    /** Whether `==` can compare values of types `t1` and `t2`. The classes of a hierarchy are all represented
      * by the C type of its top class (see ClassLifter), the static length of an array field is not part of
      * its type in Stainless, and C promotes integers before comparing them as Scala widens them (a literal
      * pattern can compare a `Byte` scrutinee with an `Int` literal, for instance).
      */
    def isComparable(t1: CIR.Type, t2: CIR.Type): Boolean = (t1, t2) match {
      case (CIR.ClassType(cd1), CIR.ClassType(cd2)) => cd1.hierarchyTop == cd2.hierarchyTop
      case (CIR.ArrayType(base1, _), CIR.ArrayType(base2, _)) => base1 == base2
      case _ => t1 == t2 || (t1.isIntegral && t2.isIntegral)
    }
    def isPairOfT: Boolean = (ops.size == 2) && isComparable(ops(0), ops(1))

    op match {
      case _: O.FromPairOfT => check(isPairOfT)
      case _: O.FromLogical => check(isLogical)
      case _: O.FromIntegral => check(isIntegral)
      case _ => reporter.fatalError(pos, s"Unhandled check of operator $op")
    }
  }

  // Prevent some form of aliasing that verification supports but our memory model doesn't.
  // See Chapter 4: Memory, Aliasing & Mutability Models For GenC
  //     of Extending Safe C Support In Leon.
  private def checkConstructArgs(args: Seq[(CIR.Expr, Position)]): Unit = {
    // Reject arguments that have mutable type (but allow var, and arrays)

    def isVdMutable(vd: CIR.ValDef): Boolean = vd.getType.isMutable && !vd.getType.isArray

    def isRefToMutableVar(arg: (CIR.Expr, Position)): Boolean = arg._1 match {
      case CIR.Binding(vd) => isVdMutable(vd)
      case CIR.Block(exprs :+ CIR.Binding(vd)) => isVdMutable(vd) && !exprs.exists {
        case CIR.Decl(`vd`, Some(e)) => !isRefToMutableVar((e, arg._2))
        // A variable that the block declares without initial value is zero-filled (see `buildLet`)
        case CIR.Decl(`vd`, None) => true
        case _ => false
      }
      case _ => false
    }

    args find isRefToMutableVar match {
      case Some((_, pos)) =>
        reporter.fatalError(pos, s"Invalid reference: cannot construct an object from a mutable variable.")

      case _ =>
    }
  }

  /** Rejects the arguments `args` of the constructor of `cd` that give something else than a new array of a
    * constant length to a field that is an array of a fixed length. Such an array is part of the C struct of the
    * class: it has to be initialised within the struct literal, and cannot refer to another array.
    */
  private def checkFixedArrayArgs(cd: CIR.ClassDef, args: Seq[(CIR.Expr, Position)]): Unit = {
    for (((arg, pos), (field, _)) <- args zip cd.fields if field.typ.isFixedArray) arg match {
      case CIR.ArrayInit(_: CIR.ArrayAllocStatic) =>
      case _ =>
        reporter.fatalError(pos, s"The array field ${sourceName(field.id)} has a fixed length: it must be " +
          "initialised with an array literal or with `Array.fill`")
    }
  }

  private def buildBinOp(lhs0: Expr, op: O.BinaryOperator, rhs0: Expr)
                        (pos: Position)
                        (using env: Env, tm: TypeMapping) = {
    val lhs = rec(lhs0)
    val rhs = rec(rhs0)

    checkOp(op, Seq(lhs.getType, rhs.getType), pos)

    CIR.BinOp(op, lhs, rhs)
  }

  private def buildUnOp(op: O.UnaryOperator, expr0: Expr)
                       (pos: Position)
                       (using env: Env, tm: TypeMapping) = {
    val expr = rec(expr0)

    checkOp(op, Seq(expr.getType), pos)

    CIR.UnOp(op, expr)
  }

  // Create a binary AST
  private def buildMultiOp(op: O.BinaryOperator, exprs: Seq[Expr])
                          (pos: Position)
                          (using env: Env, tm: TypeMapping): CIR.BinOp = exprs.toList match {
    case Nil => reporter.fatalError(pos, "no operands")
    case a :: Nil => reporter.fatalError(pos, "at least two operands required")
    case a :: b :: Nil => buildBinOp(a, op, b)(pos)
    case a :: xs => CIR.BinOp(op, rec(a), buildMultiOp(op, xs)(pos))
  }

  // Tuples are converted to classes
  private def tuple2Class(typ: Type)(using TypeMapping): CIR.ClassDef = typ match {
    case TupleType(bases) =>
      val id = buildTupleId(bases)
      tupleResultsById.getOrElseUpdate(id, {
        val types = bases map rec
        val fields = types.zipWithIndex map { case (typ, i) => (CIR.ValDef("_" + (i+1), typ, isVar = false), Seq.empty) }
        CIR.ClassDef(id, None, fields, isAbstract = false, isExported = false, isPacked = false)
      })

    case _ => reporter.fatalError(typ.getPos, s"Unexpected ${typ.getClass} instead of TupleType")
  }

  private def castNotSupported(ct: ClassType): Boolean =
    ct.tcd.cd.isAbstract && ct.tcd.parents.nonEmpty

  /** Whether GenC represents the values of type `typ` by C function pointers: the values of function types, and
    * those of classes with a single field of such a type, which StructInliner replaces with their field. The C
    * printer can only declare variables, fields and parameters of such types: it cannot print arrays of them,
    * pointers to them, or function types taking or returning them.
    */
  private def isFunctionPointer(typ: CIR.Type): Boolean = typ match {
    case _: CIR.FunType => true
    case CIR.ClassType(cd) => cd.parent.isEmpty && cd.fields.size == 1 && isFunctionPointer(cd.fields.head._1.typ)
    case _ => false
  }

  /** Rejects at `pos` the type `typ` of a variable, field or parameter that GenC declares, if the C printer cannot
    * print it: a function type taking or returning functions, or a type for which [[checkDefinedTypes]] fails.
    */
  private def checkDeclaredType(typ: CIR.Type, pos: Position): Unit = {
    typ match {
      case CIR.FunType(_, params, ret) if (ret +: params) exists isFunctionPointer =>
        reporter.fatalError(pos, "Function types taking or returning functions are not supported by GenC")
      case _ =>
    }
    checkDefinedTypes(typ, pos)
  }

  /** Rejects at `pos` the type `typ` if GenC defines types for it that the C printer cannot print: an array of
    * function pointers, or a tuple with an element of a type for which [[checkDeclaredType]] fails. (Classes
    * check their fields themselves.) GenC defines these types even for the parameters of the dropped and the
    * manually defined functions, whose signatures it does not print.
    */
  private def checkDefinedTypes(typ: CIR.Type, pos: Position): Unit = typ match {
    case CIR.ArrayType(base, _) =>
      if (isFunctionPointer(base))
        reporter.fatalError(pos, "Arrays of functions are not supported by GenC")
      checkDefinedTypes(base, pos)
    case CIR.FunType(_, params, ret) =>
      (ret +: params) foreach { checkDefinedTypes(_, pos) }
    case CIR.ClassType(cd) if tupleResultsById.get(cd.id).contains(cd) =>
      cd.fields foreach { case (vd, _) => checkDeclaredType(vd.typ, pos) }
    case _ =>
  }

  /** Whether `typ` is a mutable class with a single field of function type, of which a reference would be a pointer
    * to a function (see [[isFunctionPointer]]). GenC passes the parameters of mutable types by reference, and makes
    * the local variables initialised with a variable or a field of such types references to them.
    */
  private def isMutableFunctionPointer(typ: CIR.Type): Boolean = typ.isMutable && isFunctionPointer(typ)

  /** Whether the value of `e` is a variable or a field, of which a local variable initialised with `e` becomes a
    * reference if it has a mutable type.
    */
  private def isVariableOrField(e: Expr): Boolean = e match {
    case _: Variable | _: ClassSelector | _: TupleSelect => true
    case Annotated(body, _) => isVariableOrField(body)
    case Let(_, _, body) => isVariableOrField(body)
    case LetVar(_, _, body) => isVariableOrField(body)
    case Block(_, last) => isVariableOrField(last)
    case _ => false
  }

  /****************************************************************************************************
   *                                                       Pattern Matching helper functions          *
   ****************************************************************************************************/
  // NOTE We don't rely on ExprOps.matchToIfThenElse because it doesn't apply well with
  //      side-effects and type casting.

  private case class PMCase(cond: CIR.Expr, guardOpt: Option[CIR.Expr], body: CIR.Expr) {
    def fullCondition: CIR.Expr = guardOpt match {
      case None => cond
      case Some(guard) if cond == CIR.True => guard
      case Some(guard) => CIR.BinOp(O.And, cond, guard)
    }
  }

  private def convertPatMap(scrutinee0: Expr, cases0: Seq[MatchCase])(using env: Env, tm: TypeMapping): CIR.Expr = {
    require(cases0.nonEmpty)

    def withTmp(typ: Type, value: Expr, env: Env): (Variable, Some[CIR.Decl], Env) = {
      val tmp0 = ValDef.fresh("tmp", typ)
      val tmpId = env.localNames(tmp0.id)
      val tmpTyp = rec(typ)
      val tmp = CIR.ValDef(tmpId, tmpTyp, isVar = false)
      val pre = CIR.Decl(tmp, Some(rec(value)(using env, tm)))
      val newBindings = env.bindings + ((tmp0, instantiateType(typ, tm)) -> tmp)

      (tmp0.toVariable, Some(pre), env.copy(bindings = newBindings))
    }

    def scrutRec(scrutinee0: Expr): (Expr, Option[CIR.Expr], Env) = scrutinee0 match {
      case v: Variable => (v, None, env)

      case Block(Nil, v: Variable) => (v, None, env)
      case Block(init, v: Variable) => (v, Some(rec(Block(init.init, init.last))), env)

      // A field selection is bound to a temporary rather than re-evaluated in each case, so that a
      // case body that reassigns the field does not change what the pattern binders refer to. If
      // the field has a mutable type, the Referentiator makes the temporary a pointer to the field,
      // so mutations through the binders still reach the original object.
      case _: ClassSelector | _: TupleSelect =>
        withTmp(scrutinee0.getType, scrutinee0, env)

      case select @ ArraySelect(_: Variable, _: Variable | _: BVLiteral) => (select, None, env)
      case select @ ArraySelect(array: Variable, index) =>
        // Save idx into a temporary variable, but apply patmat on array access.
        // This way, the index is computed once only.
        val (newIndex, preOpt, newEnv) = withTmp(BVType(true, 32), index, env)
        val newSelect = ArraySelect(array, newIndex)
        (newSelect, preOpt, newEnv)

      case select @ ArraySelect(a, i) =>
        reporter.fatalError(scrutinee0.getPos, s"array select $a[$i] is not supported by GenC (${a.getClass}, ${i.getClass})")

      case Assert(_, _, body) => scrutRec(body)
      case Assume(_, body) => scrutRec(body)

      case _: Application | _: FunctionInvocation | _: ADT | _: LetVar | _: Let | _: Tuple | _: IfExpr =>
        withTmp(scrutinee0.getType, scrutinee0, env)

      case e => reporter.fatalError(e.getPos, s"scrutinee ${e.asString} (${e.getClass}) is not supported by GenC")
    }

    val (scrutinee, preOpt, newEnv) = scrutRec(scrutinee0)

    val cases = cases0 map { caze => convertCase(scrutinee, caze)(using newEnv, tm) }

    // Stainless verifies that matches are exhaustive, so the last case needs no condition (as in `matchToIfThenElse`):
    // with one, the C compiler would see a path through no case, and warn that the function may not return a value.
    // Guards have no effects (see `EffectsChecker`), so dropping the last one drops no effect.
    val patmat = cases.init.foldRight(cases.last.body) { case (caze, acc) =>
      CIR.IfElse(caze.fullCondition, caze.body, acc)
    }

    preOpt match {
      case None => patmat
      case Some(pre) => CIR.buildBlock(pre :: patmat :: Nil)
    }
  }

  // Substitute a binder (vd) by the scrutinee (or a more appropriate expression) in the given expression
  private def substituteBinder(vd: ValDef, replacement: Expr, expr: Expr): Expr =
    exprOps.replaceFromSymbols(OrderedMap(vd -> replacement), expr)

  private def buildConjunction(exprs: Seq[CIR.Expr]): CIR.Expr = exprs.foldRight[CIR.Expr](CIR.True) { case (e, acc) =>
    if (e == CIR.True) acc // Don't add trivialities in the conjunction
    else if (acc == CIR.True) e
    else CIR.BinOp(O.And, e, acc)
  }

  // Extract the condition, guard and body (rhs) of a match case
  private def convertCase(initialScrutinee: Expr, caze: MatchCase)(using env: Env, tm: TypeMapping): PMCase = {
    // We need to keep track of binder (and binders in sub-patterns) and their appropriate
    // substitution. We do so in an Imperative manner with variables -- sorry FP, but it's
    // much simpler that way! However, to encapsulate things a bit, we use the `update`
    // function to update both the guard and rhs safely. When we have finished converting
    // every cases, we'll be able to convert the guard and rhs to IR.
    var guardOpt = caze.optGuard
    var body = caze.rhs

    def update(binderOpt: Option[ValDef], replacement: Expr): Unit = binderOpt match {
      case Some(binder) =>
        guardOpt = guardOpt map { guard => substituteBinder(binder, replacement, guard) }
        body = substituteBinder(binder, replacement, body)

      case None => ()
    }

    // For the main pattern and its subpatterns, we keep track of the "current" scrutinee
    // expression (after cast, field access, and other similar operations).
    def ccRec(pat: Pattern, scrutinee: Expr): CIR.Expr = pat match {
      case InstanceOfPattern(b, ct) =>
        val cast = AsInstanceOf(scrutinee, ct)
        update(b, cast)

        rec(IsInstanceOf(scrutinee, ct))

      case WildcardPattern(b) =>
        update(b, scrutinee)
        CIR.True

      case ClassPattern(b, ct, subs) =>
        val (checkType, cast) =
          if (scrutinee.getType == ct) CIR.True -> scrutinee // Omit useless type checks & casts
          else rec(IsInstanceOf(scrutinee, ct)) -> AsInstanceOf(scrutinee, ct)

        update(b, cast)

        // Use the classDef fields to have the original identifiers!
        val checkSubs = (ct.tcd.fields zip subs) map { case (field, sub) =>
          ccRec(sub, ClassSelector(cast, field.id))
        }

        // Luckily, there are no block involved so we can have a simple conjunction
        buildConjunction(checkType +: checkSubs)

      case TuplePattern(b, subs) =>
        // Somewhat similar to CaseClassPattern, but simpler
        update(b, scrutinee)

        val checkSubs = subs.zipWithIndex map { case (sub, index) =>
          ccRec(sub, TupleSelect(scrutinee, index+1))
        }

        buildConjunction(checkSubs)

      case LiteralPattern(b, lit) =>
        update(b, scrutinee)
        buildBinOp(scrutinee, O.Equals, lit)(pat.getPos)

      case AlternativePattern(_, _) =>
        reporter.fatalError(pat.getPos, s"Alternative Pattern, a.k.a pattern disjunction, is not yet supported by GenC")

      case RefinementPattern(pat, pred) =>
        reporter.fatalError(pat.getPos, s"Refinement Pattern, a.k.a pattern with a predicate, is not yet supported by GenC")

      case UnapplyPattern(_, _, _, _, _) =>
        reporter.fatalError(pat.getPos, s"Unapply Pattern, a.k.a. Extractor Objects, is not supported by GenC")
    }

    val cond = ccRec(caze.pattern, initialScrutinee)

    PMCase(cond, guardOpt map rec, rec(body))
  }



  /****************************************************************************************************
   *                                                       Recursive conversion                       *
   ****************************************************************************************************/
  private def rec(id: Identifier, withUnique: Boolean = true): CIR.Id = {
    if (withUnique) id.uniqueNameDelimited("_")
    else id.name
  }

  /****************************************************************************************************
   *                                                       Names                                      *
   ****************************************************************************************************/

  // The definitions are translated with provisional identifiers: their C names depend on each other (the
  // name of a definition is qualified when another definition has it, and a variable cannot have the name
  // of a definition at file scope), so they are chosen once the whole program is translated (see `names`).

  private var provisionalCount = 0

  /** A provisional identifier for a definition of source name `name`: no two definitions have the same, and
    * it is not a C identifier.
    */
  private def provisional(name: String): CIR.Id = {
    provisionalCount += 1
    s"$name#$provisionalCount"
  }

  /** The source name of the definition of provisional identifier `id`, for the error messages. */
  private def sourceName(id: CIR.Id): String = id.takeWhile(_ != '#')

  /** An identifier of the translated program that `names` does not name. It is not provisional: the fields of
    * the tuples, for instance, have the same names in every program.
    */
  def unnamed(id: CIR.Id): CIR.Id = {
    assert(!id.contains('#'), s"The provisional identifier $id has no C name")
    id
  }

  /** A definition at file scope of the generated program, and whether the generated code defines it. */
  private case class Global(definition: CNames.Definition, isDefined: Boolean, pos: Position)

  /** The definitions at file scope by provisional identifier, in the order in which the translation reaches them. */
  private val globals = MutableOrderedMap[CIR.Id, Global]()
  private val globalIds = MutableOrderedMap[Any, CIR.Id]()

  /** The provisional identifier of the definition at file scope that `key` identifies.
    *
    * @param path      its source name and those of the definitions that enclose it
    * @param types     the types that tell it apart from the other instantiations of its source definition
    * @param keepsName whether it has its source name in C, as C code that GenC does not generate refers to it:
    *                  it is exported, annotated with `@cCode.noMangling`, or defined outside of the generated code
    * @param isDefined whether the generated code defines it
    */
  private def globalId(
    key: Any, path: CNames.Path, types: Seq[Type], keepsName: Boolean, isDefined: Boolean, pos: Position
  ): CIR.Id =
    globalIds.getOrElseUpdate(key, {
      val id = provisional(path.name)
      globals(id) = Global(CNames.Definition(path, types flatMap typeNames, keepsName), isDefined, pos)
      id
    })

  private def globalFieldId(cd: ClassDef, vd: ValDef): CIR.Id = {
    val classPath = pathOf(cd.id)
    val path = CNames.Path(vd.id.name, classPath.enclosing :+ classPath.name)
    val keepsName = cd.isGlobalExternal ||
      vd.flags.exists(flag => flag.name == "cCode.export" || flag.name == "cCode.noMangling")
    globalId(("global-field", cd.id, vd.id), path, Seq.empty, keepsName, isDefined = !cd.isGlobalExternal, vd.getPos)
  }

  /** The variables of a function or of the value of a global, or the fields of a class, by provisional
    * identifier and with their source names, in the order of their translation.
    */
  private class Scope(val ofVariables: Boolean) {
    val definitions = ListBuffer[(CIR.Id, String)]()

    def apply(id: Identifier): CIR.Id = apply(id.name)

    def apply(name: String): CIR.Id = {
      val id = provisional(name)
      definitions += id -> name
      id
    }
  }

  private val scopes = ListBuffer[Scope]()

  /** The headers that the generated code includes: those that every generated file includes, and those of the
    * functions and of the types that the program defines in C.
    */
  private val includes = LinkedHashSet[String]("limits.h") ++= CPrinter.requiredIncludes

  private def newScope(ofVariables: Boolean): Scope = {
    val scope = new Scope(ofVariables)
    scopes += scope
    scope
  }

  /** The C name of each provisional identifier of the translated program.
    *
    *   - The definitions at file scope are named by `CNames.names`: each has its source name, qualified by the
    *     definitions that enclose it if another definition has that name or if C reserves it.
    *   - A variable has its source name, followed by a number if a definition at file scope or an earlier
    *     variable of its function has that name, or if C reserves it.
    *   - A field has its source name, followed by a number if C reserves it.
    *
    * C reserves its keywords and the names of the standard headers that the generated code includes.
    */
  def names(): Map[CIR.Id, CIR.Id] = {
    val reserved = CNames.reserved(includes)
    val result = MutableOrderedMap[CIR.Id, CIR.Id]()

    val globalNames = CNames.names(globals.values.map(_.definition).toSeq, reserved)
    for ((id, name) <- globals.keys zip globalNames) result(id) = name

    // The generated code cannot define a name that C reserves, nor two definitions of the same name
    val defined = globals.toSeq.filter { case (_, global) => global.isDefined && global.definition.keepsName }
    for ((name, sameName) <- defined.orderedGroupBy { case (id, _) => result(id) }.toSeq.sortBy(_._1)) {
      val pos = sameName.last._2.pos
      val kept = "the definitions that are exported or annotated with `@cCode.noMangling` keep their names in C"
      if (reserved(name))
        reporter.fatalError(pos, s"The name $name is reserved in C, and $kept")
      if (sameName.size > 1)
        reporter.fatalError(pos, s"The name $name would be defined ${sameName.size} times, as $kept")
    }

    val taken = reserved ++ globalNames
    for (scope <- scopes) {
      val scopeNames = new CNames.Allocator(if (scope.ofVariables) taken else reserved)
      for ((id, name) <- scope.definitions) result(id) = scopeNames(CNames.clean(name))
    }

    result.toOrderedMap
  }

  private def convertedField(ct: ClassType, fieldId: Identifier)(using tm: TypeMapping): CIR.ValDef = {
    val cd = rec(ct)
    val idx = ct.tcd.fields.indexWhere(_.id == fieldId)
    if (idx < 0)
      reporter.fatalError(ct.getPos, s"Unexpected field ${fieldId.asString} in class ${ct.id.asString}")
    cd.fields(idx)._1
  }

  // Try first to fetch the function from cache to handle recursive funcitons.
  private def rec(fa: FunAbstraction, tps: Seq[Type])(using tm0: TypeMapping, env: Env): CIR.FunDef = {
    val cacheKey = (fa, tps, tm0)
    funResults.getOrElse(cacheKey, {

    val id = buildId(fa, tps)(using tm0, env)

    val ctxDBAbs = fa match {
      case Outer(_) => Seq()
      case Inner(lfd) => ctxDB(lfd)
    }

    val exprt = fa match {
      case Outer(fd) if fd.isExported => true
      case _ => false
    }

    val tpSubst: TypeMapping = (fa.tparams.map(_.tp) zip tps).toOrderedMap.filter(tt => tt._1 != tt._2)

    // Warn user about recursivity: this is not MISRA compliant unless it is very tightly controlled.
    // NOTE this check is done after VC are removed.

    // FIXME: Add this warning
    // if (tfd.fd.isRecursive(deps.syms))
      // reporter.warning(s"MISRA rules state that recursive functions should be very tightly controlled; ${tfd.id} is recursive")

    // We have to manually specify tm1 from now on to avoid using tm0. We mark tm1 as
    // implicit as well to generate ambiguity at compile time to avoid forgetting a call site.
    given tm1: TypeMapping = tm0 ++ tpSubst

    // Make sure to get the id from the function definition, not the typed one, as they don't always match.
    // Remove global parameters
    given localNames: Scope = newScope(ofVariables = true)
    val newParams = fa.params.filter(vd => !isGlobal(vd.tpe))
    val paramTypes = newParams map { p => rec(p.getType) }
    val paramIds = newParams map { p => localNames(p.id) }
    val params = (paramIds zip paramTypes) map { case (id, typ) => CIR.ValDef(id, typ, isVar = false) }

    // Extract the context for the function definition, taking care of the remaining generic types in the context.

    val funCtx = ctxDBAbs map { c => convertVarInfoToArg(c) }

    // Captured variables are passed by reference, but the C printer cannot print pointers to functions
    for ((c, vd) <- ctxDBAbs zip funCtx if isFunctionPointer(vd.typ))
      reporter.fatalError(fa.getPos, s"Nested functions capturing a function (${c.vd.id.asString}) are not supported by GenC")

    val returnType = rec(fa.returnType)
    if (!fa.isManuallyDefined && !fa.isDropped && returnType.containsArray)
      reporter.fatalError(fa.getPos, "Returning arrays from function is not supported by GenC")

    // The C printer prints the signatures of the functions that GenC defines, not those of the dropped and the
    // manually defined functions
    if (!fa.isManuallyDefined && !fa.isDropped) {
      for ((p, typ) <- newParams zip paramTypes) {
        checkDeclaredType(typ, p.getPos)
        if (isMutableFunctionPointer(typ))
          reporter.fatalError(p.getPos, "References to mutable classes with a single field of function type are not supported by GenC")
      }
      checkDeclaredType(returnType, fa.getPos)
    } else {
      for ((p, typ) <- newParams zip paramTypes) checkDefinedTypes(typ, p.getPos)
      checkDefinedTypes(returnType, fa.getPos)
    }

    val isPure = fa.flags.contains(IsPure) || (
      analysis.effects(fa.fullBody).isEmpty &&
      !fa.isExtern &&
      !fa.isManuallyDefined &&
      !symbols.dependencies(fa.id).exists { (fid: Identifier) => symbols.lookupFunction(fid) match {
        case Some(fd) if !fd.flags.contains(IsPure) => fd.isExtern || fd.isManuallyDefined
        case _ => false
      }}
    )

    // Build a partial function without body in order to support recursive functions
    val fun = CIR.FunDef(id, returnType, funCtx, params, null, exprt, isPure)

    funResults.update(cacheKey, fun) // Register with the callee TypeMapping, *not* the newer

    // Now proceed with the body
    val body: CIR.FunBody =
      if (fa.isManuallyDefined) {
        val Seq(StringLiteral(code), StringLiteral(headerIncludes0), StringLiteral(cIncludes0)) = fa.extAnnotations(manualDefAnnotation): @unchecked
        val headerIncludes =
          if (headerIncludes0.isEmpty) Nil
          else { headerIncludes0 split ':' }.toSeq
        val cIncludes =
          if (cIncludes0.isEmpty) Nil
          else { cIncludes0 split ':' }.toSeq
        includes ++= headerIncludes
        includes ++= cIncludes
        CIR.FunBodyManual(headerIncludes, cIncludes, code.stripMargin)
      } else if (fa.isDropped) {
        CIR.FunDropped(fa.isVal)
      } else {
        // Build the new environment from context and parameters
        val ctxKeys: Seq[(ValDef, Type)] = ctxDBAbs map { c => c.vd -> instantiateType(c.typ, tm1) }
        val ctxEnv: Seq[((ValDef, Type), CIR.ValDef)] = ctxKeys zip funCtx

        val paramKeys: Seq[(ValDef, Type)] = newParams map { p => p -> instantiateType(p.getType, tm1) }
        val paramEnv: Seq[((ValDef, Type), CIR.ValDef)] = paramKeys zip params

        val newBindings = env.bindings ++ ctxEnv ++ paramEnv
        val bodyWithoutSpecs = exprOps.BodyWithSpecs(fa.fullBody).letsAndBody

        // Recurse on the FunDef body, and not the TypedFunDef one, in order to keep the correct identifiers.
        // A function body is never a global initialiser, even when the function is first reached from one
        // (e.g., through a constant of function type).
        val path = fa match {
          case Outer(fd) => pathOf(fd.id).enclosing :+ fd.id.name
          case Inner(lfd) => env.lfdOwners(lfd.id) :+ lfd.id.name
        }
        val bodyEnv = env.copy(
          bindings = newBindings, path = path, localNames = localNames, inGlobalInit = false, inHeaderInit = false
        )
        CIR.FunBodyAST(rec(bodyWithoutSpecs)(using bodyEnv, tm1))
      }

    // Now that we have a body, we can fully build the FunDef
    fun.body = body

    fun
  })}

  // We need a type mapping only when converting context argument to remove the remaining generics.
  private def rec(typ: Type)(using tm: TypeMapping): CIR.Type = typ match {
    case UnitType() => CIR.PrimitiveType(PT.UnitType)
    case BooleanType() => CIR.PrimitiveType(PT.BoolType)

    case BVType(true, 8) => CIR.PrimitiveType(PT.Int8Type)
    case BVType(true, 16) => CIR.PrimitiveType(PT.Int16Type)
    case BVType(true, 32) => CIR.PrimitiveType(PT.Int32Type)
    case BVType(true, 64) => CIR.PrimitiveType(PT.Int64Type)

    case BVType(false, 8) => CIR.PrimitiveType(PT.UInt8Type)
    case BVType(false, 16) => CIR.PrimitiveType(PT.UInt16Type)
    case BVType(false, 32) => CIR.PrimitiveType(PT.UInt32Type)
    case BVType(false, 64) => CIR.PrimitiveType(PT.UInt64Type)

    case CharType() => CIR.PrimitiveType(PT.CharType)
    case StringType() => CIR.PrimitiveType(PT.StringType)

    // For both case classes and abstract classes:
    case ct: ClassType =>
      val tcd = ct.tcd
      val cd = tcd.cd
      if (cd.isDropped) {
        CIR.DroppedType
      } else if (cd.isManuallyTyped) {
        val typeDef = cd.getManualType
        includes ++= typeDef.include
        CIR.TypeDefType(buildId(ct), typeDef.alias, typeDef.include, cd.isExported)
      } else {
        CIR.ClassType(rec(ct))
      }

    case ArrayType(base) => CIR.ArrayType(rec(base), None)

    case TupleType(_) => CIR.ClassType(tuple2Class(typ))

    case FunctionType(from, to) => CIR.FunType(ctx = Nil, params = from map rec, ret = rec(to))

    case tp: TypeParameter => rec(instantiateType(tp, tm))

    case t => reporter.fatalError(t.getPos, s"Type tree ${t.asString} (${t.getClass}) not handled by GenC component")
  }

  private def rec(ct: ClassType)(using tm: TypeMapping): CIR.ClassDef = {
    val cacheKey = (ct, tm)
    classResults.getOrElseUpdate(cacheKey, {
    // Convert the whole class hierarchy to register all siblings, in a top down fasion, that way
    // each children class in the the CIR hierarchy get registered to its parent and we can keep track
    // of all of them.

    type Translation = Map[ClassType, CIR.ClassDef]

    def recTopDown(ct: ClassType, parent: Option[CIR.ClassDef], acc: Translation): Translation = {
      val tcd = ct.tcd
      val cd = tcd.cd
      val id = buildId(ct)

      if (cd.isDropped || cd.isManuallyTyped)
        reporter.fatalError(ct.getPos, s"${ct.id.asString} is not convertible to ClassDef in GenC")

      if (cd.isCaseObject)
        reporter.fatalError(ct.getPos, s"Case objects (${ct.id.asString}) are not convertible to ClassDef in GenC")

      val clazz = classResultsById.getOrElse(id, {
        val fieldNames = newScope(ofVariables = false)

        def buildFieldId(vd: ValDef): CIR.Id =
          if (cd.isGlobal) globalFieldId(cd, vd)
          else fieldNames(vd.id)

        val fields = tcd.fields.map(vd => vd.tpe match {
          case ArrayType(base) if arrayLengthsMap.contains(vd.id) =>
            val length = arrayLengthsMap(vd.id)
            // The array is a fixed-length C array, and C forbids zero-length arrays
            if (length <= 0)
              reporter.fatalError(vd.getPos,
                s"The length of array ${vd.id.asString} specified in the class invariant of ${cd.id.asString} " +
                s"must be positive, but is $length")
            (CIR.ValDef(buildFieldId(vd), CIR.ArrayType(rec(base), Some(length)), vd.flags.contains(IsVar)), flagsToModes(vd.flags))
          case typ =>
            (CIR.ValDef(buildFieldId(vd), rec(typ), vd.flags.contains(IsVar)), flagsToModes(vd.flags))
        })
        (fields zip tcd.fields) foreach { case ((field, _), vd) => checkDeclaredType(field.typ, vd.getPos) }

        val newClazz = CIR.ClassDef(id, parent, fields, cd.isAbstract, cd.isExported, cd.isPacked)
        classResultsById.update(id, newClazz)
        newClazz
      })
      val fields = clazz.fields
      val newAcc = acc + (ct -> clazz)
      if (cd.isGlobal) {
        assert(parent.isEmpty, "Classes annotated with `@cCode.global` cannot have parents")
        assert(cd.children.isEmpty, "Classes annotated with `@cCode.global` cannot have children")
        assert(cd.tparams.isEmpty, "Classes annotated with `@cCode.global` cannot have type parameters")

        val paramInits = syms.paramInits(cd.id)
        if (cd.isGlobalDefault) {
          if (paramInits.length != fields.length)  {
            reporter.fatalError(cd.getPos,
              "Variables in classes annotated with `@cCode.global` must all be initialized for GenC.\n" +
              s"We found ${paramInits.length} initializations instead of ${fields.length}."
            )
          }
          for ((((field, modes0), paramInit), vd) <- fields.zip(paramInits).zip(tcd.fields)) {
            val modes = withConst(field, modes0)
            given initEnv: Env = emptyEnv(inGlobalInit = true, inHeaderInit = isDefinedInHeader(modes))
            val decl = (CIR.Decl(field, Some(rec(paramInit.fullBody))), modes)
            if (declResults.map(_._1.vd).contains(field)) {
              reporter.fatalError(cd.getPos, s"Global variable ${sourceName(field.id)} is defined twice")
            }
            declResults.append(decl)
          }
        } else if (cd.isGlobalUninitialized) {
          for (((field, modes), vd) <- fields.zip(tcd.fields)) {
            declResults.append((CIR.Decl(field, None), modes))
          }
        } else if (cd.isGlobalExternal) {
          for ((field, _) <- fields) declResults.append((CIR.Decl(field, None), Seq(External)))
        }
        newAcc
      } else {
        // Recurse down
        val children = cd.children map { _.typed(ct.tps) }
        children.foldLeft(newAcc) { case (currentAcc, child) => recTopDown(child.toType, Some(clazz), currentAcc) }
      }
    }

    val translation = recTopDown(syms.getClass(root(ct.id)).typed(ct.tps).toType, None, OrderedMap.empty)
    translation(ct)
    })
  }

  private def recArgs(args: Seq[Expr])(using env: Env, tm0: TypeMapping): Seq[CIR.Expr] = {
    def exprNeedsBinding(e: Expr): Boolean = e match {
      case _: Variable => false
      case ClassSelector(recv, _) => exprNeedsBinding(recv)
      case TupleSelect(recv, _) => exprNeedsBinding(recv)
      case ArraySelect(array, _) => exprNeedsBinding(array)
      case _ => true
    }

    args.map { e =>
      val tpe = e.getType
      val irTpe = rec(tpe)
      // Arguments that are mutable (and not an array) gets transformed to Reference by the Referentiator later on.
      // To simplify its task, expressions that are (more or less) non-lvalues get bound to a fresh variable
      // so we can take their address.
      // For example, given:
      //   case class Ref(var x: Int)
      //
      //   def f(v: Int): Unit = {
      //      g(Ref(v + 42))
      //   }
      //   def g(r: Ref): Unit = ()
      //
      // We would introduce a `val tmp = Ref(v)` and have that passed to g instead.
      // The resulting C code would be:
      //   void f(int32_t v) {
      //     int32_t tmp = v + 42; // `tmp` introduced here
      //     int32_t *norm = &tmp; // `norm` introduced by the normalisation phase
      //     g(norm);
      //   }
      if (!irTpe.isArray && irTpe.isMutable && exprNeedsBinding(e)) {
        val vd = ValDef(FreshIdentifier("tmp"), tpe)
        buildLet(vd, e, vd.toVariable, false)
      } else {
        rec(e)
      }
    }
  }

  private def rec(e: Expr)(using env: Env, tm0: TypeMapping): CIR.Expr = e match {

    case Annotated(body, _) => rec(body)

    // Casts introduced by Stainless with an assumption
    case Assume(IsInstanceOf(expr1, tpe1), Annotated(AsInstanceOf(expr2, tpe2), flags))
      if flags.contains(DropVCs) && expr1 == expr2 && tpe1 == tpe2 =>
      rec(expr1)

    case Decreases(_, body) => rec(body)

    case Assert(cond, Some("Dynamic precondition check"), body) =>
      CIR.buildBlock(Seq(
        CIR.Assert(rec(cond)),
        rec(body)
      ))
    case Assert(_, _, body) => rec(body)
    case Assume(_, body) => rec(body)

    case UnitLiteral() => CIR.Lit(L.UnitLit)
    case BooleanLiteral(v) => CIR.Lit(L.BoolLit(v))

    case bv@BVLiteral(true, _, 8) => CIR.Lit(L.Int8Lit(bv.toBigInt))
    case bv@BVLiteral(true, _, 16) => CIR.Lit(L.Int16Lit(bv.toBigInt))
    case bv@BVLiteral(true, _, 32) => CIR.Lit(L.Int32Lit(bv.toBigInt))
    case bv@BVLiteral(true, _, 64) => CIR.Lit(L.Int64Lit(bv.toBigInt))

    case bv@BVLiteral(false, _, 8) => CIR.Lit(L.UInt8Lit(bv.toBigInt))
    case bv@BVLiteral(false, _, 16) => CIR.Lit(L.UInt16Lit(bv.toBigInt))
    case bv@BVLiteral(false, _, 32) => CIR.Lit(L.UInt32Lit(bv.toBigInt))
    case bv@BVLiteral(false, _, 64) => CIR.Lit(L.UInt64Lit(bv.toBigInt))

    case CharLiteral(v) => CIR.Lit(L.CharLit(v))
    case StringLiteral(v) => CIR.Lit(L.StringLit(v))

    case Block(es, last) => CIR.buildBlock((es.filterNot {
      case fi: FunctionInvocation if syms.getFunction(fi.id).flags.contains(Ghost) => true
      case fi: FunctionInvocation =>
        val fd = syms.getFunction(fi.id)
        fd.id.name == "ghost" && fd.params.length == 1 && fd.params.head.flags.contains(Ghost)
      case _ => false
    } :+ last) map rec)

    case v: Variable => buildBinding(v.toVal)

    case Let(x, e, body) if isGlobal(x.getType) => rec(body)
    case Let(x, e, body) => buildLet(x, e, body, isVar = false)
    case LetVar(x, e, body) => buildLet(x, e, body, isVar = true)

    case Assignment(v, expr) => CIR.Assign(buildBinding(v.toVal), rec(expr))

    case FieldAssignment(obj, fieldId, expr) =>
      obj.getType match {
        case ct: ClassType if isGlobal(ct) =>
          CIR.Assign(CIR.Binding(convertedField(ct, fieldId)), rec(expr))

        case ct: ClassType =>
          CIR.Assign(CIR.FieldAccess(rec(obj), convertedField(ct, fieldId).id), rec(expr))

        case typ =>
          reporter.fatalError(e.getPos, s"Unexpected type $typ. Only class type are expected to update fields")
      }

    case LetRec(lfds, body) =>
      // We don't have to traverse the nested function now because we already have their contexts
      rec(body)(using env.copy(
        lfds = env.lfds ++ lfds.map(lfd => lfd.id -> lfd),
        lfdOwners = env.lfdOwners ++ lfds.map(lfd => lfd.id -> env.path)
      ), tm0)

    case FunctionInvocation(id, Seq(), Seq()) if syms.getFunction(id).isVal =>
      val fd = syms.getFunction(id)
      val isDefine = fd.flags.exists(_.name == "cCode.define")
      // A macro is visible from the value of a global given in the C file, and from the value of a
      // global given in the header file (an exported constant or macro) only if it is exported as well.
      val isVisibleMacro = isDefine && (!env.inHeaderInit || fd.isExported)
      if (env.inGlobalInit && !fd.isDropped && !isVisibleMacro) {
        // In C, the initial value of a global must be a constant expression, which a `const`
        // variable is not. We therefore inline the values of constants referenced from the
        // initial values of other globals (macros are kept by name where they are visible).
        translateValue(fd)(rec(fd.fullBody))
      } else {
        registerVal(fd)
        CIR.Binding(CIR.ValDef(buildId(fd), rec(fd.returnType), false))
      }

    case fi @ FunctionInvocation(id, tps, args) =>
      val fd = syms.getFunction(id)
      val tfd = fd.typed(tps)
      val fun = rec(Outer(fd), tps)(using tm0, env.copy(inExported = fd.isExported))
      locally {
        given tm1: TypeMapping = tm0 ++ tfd.tpSubst
        val filteredArgs = args.zip(fd.params).filter {
          case (arg, vd) => !isGlobal(vd.tpe)
        }.map(_._1)
        val newArgs = recArgs(filteredArgs)
        CIR.App(fun.toVal, Seq(), newArgs)
      }

    case ApplyLetRec(id, tparams, tpe, tps, args) =>
      val lfd = env.lfds(id)
      val fun = rec(Inner(lfd), tps)
      val tpSubst: TypeMapping = (lfd.tparams.map(_.tp) zip tps).toOrderedMap.filter(tt => tt._1 != tt._2)
      locally {
        given tm1: TypeMapping = tm0 ++ tpSubst
        val extra = ctxDB(lfd) map { c => convertVarInfoToParam(c) }
        val args2 = recArgs(args)
        CIR.App(fun.toVal, extra, args2)
      }

    case Application(fun0, args0) =>
      // Contrary to FunctionInvocation, Application of function-like object do not have to extend their
      // context as no environment variables are allowed to be captured.
      val fun = rec(fun0) match {
        case e if e.getType.isInstanceOf[CIR.FunType] => CIR.FunRef(e)
        case e => reporter.fatalError(fun0.getPos, s"Expected a binding but got $e of type ${e.getClass}.")
      }
      val args = recArgs(args0)

      CIR.App(fun, Nil, args)

    case Lambda(argsA, FunctionInvocation(id, tps, argsB)) =>
      val fd = syms.getFunction(id)
      val tfd = fd.typed(tps)
      // Lambda are okay for GenC iff they do not capture variables and call a function directly.
      // Additionally, the called function should not capture any environment variable.
      if ((argsA map { _.toVariable }) != argsB) {
        val strA = argsA.mkString("[", ", ", "]")
        val strB = argsB.mkString("[", ", ", "]")
        reporter.debug(s"This is a capturing lambda because: $strA != $strB")
        reporter.fatalError(e.getPos, s"Capturing lambda are not supported by GenC")
      }

      val fun = rec(Outer(fd), tps)

      if (fun.ctx.nonEmpty) {
        reporter.debug(s"${fun.id} is capturing some variables: ${fun.ctx mkString ", "}")
        reporter.fatalError(e.getPos, s"Function capturing their environment cannot be used as value")
      }

      fun.toVal

    case Lambda(args0, body0) =>
      reporter.debug(s"This is an unamed function; support is currently missing")
      reporter.debug(s"args = $args0, body = $body0 (${body0.getClass})")
      reporter.fatalError(e.getPos, s"Lambdas that don't directly invoke a function are not (yet) supported")

    case ClassConstructor(ct, args) =>
      val cd = syms.getClass(ct.id)
      val ct2 = rec(ct)
      // The array given to a field of a fixed length has the length that the class invariant gives, so its size
      // is not evaluated, and must not have effects
      val sizedArgs = args.zip(ct2.fields).map {
        case (array @ LargeArray(elems, default, size, base), (field @ CIR.ValDef(_, CIR.ArrayType(_, Some(length)), _), _)) =>
          if (analysis.effects(size).nonEmpty)
            reporter.fatalError(array.getPos, s"The array field ${sourceName(field.id)} has a fixed length, so the " +
              "size given to `Array.fill` is not evaluated: it must not have effects")
          LargeArray(elems, default, Int32Literal(length), base).copiedFrom(array)
        case (arg, _) => arg
      }
      val args2 = recArgs(sizedArgs)
      val positions = args map { _.getPos }

      checkConstructArgs(args2 zip positions)
      checkFixedArrayArgs(ct2, args2 zip positions)

      CIR.Construct(ct2, args2)

    case ClassSelector(obj, fieldId) =>
      val ct = obj.getType.asInstanceOf[ClassType]
      if (isGlobal(ct)) {
        CIR.Binding(convertedField(ct, fieldId))
      } else {
        CIR.FieldAccess(rec(obj), convertedField(ct, fieldId).id)
      }

    case tuple @ Tuple(args0) =>
      val clazz = tuple2Class(tuple.getType)
      checkDefinedTypes(CIR.ClassType(clazz), tuple.getPos)
      val args = recArgs(args0)
      val poss = args0 map { _.getPos }

      checkConstructArgs(args zip poss)

      CIR.Construct(clazz, args)

    case TupleSelect(tuple, idx) =>
      CIR.FieldAccess(rec(tuple), "_" + idx)

    case ArrayLength(array) => CIR.ArrayLength(rec(array))

    case ArraySelect(array, index) => CIR.ArrayAccess(rec(array), rec(index))

    case ArrayUpdated(array, index, newValue) => reporter.fatalError(e.getPos, s"Unsupported copy of array")

    case ArrayUpdate(array, index, value) =>
      CIR.Assign(CIR.ArrayAccess(rec(array), rec(index)), rec(value))

    case Swap(array1, index1, array2, index2) =>
      val ArrayType(base) = array1.getType: @unchecked
      val a1 = rec(array1)
      val a2 = rec(array2)
      val i1 = rec(index1)
      val i2 = rec(index2)
      val tmpId = rec(FreshIdentifier("tmp"))
      val tmpVd = CIR.ValDef(tmpId, rec(base), false)
      val tmp = CIR.Binding(tmpVd)
      CIR.buildBlock(Seq(
        CIR.Decl(tmpVd, Some(CIR.ArrayAccess(a1, i1))),
        CIR.Assign(CIR.ArrayAccess(a1, i1), CIR.ArrayAccess(a2, i2)),
        CIR.Assign(CIR.ArrayAccess(a2, i2), tmp),
      ))

    case CellSwap(cell1, cell2) =>
      val cellBaseType = cell1.getType.asInstanceOf[ClassType].tps.head
      val cellClassDef = symbols.lookup.get[ClassDef]("stainless.lang.Cell").get
      val vFieldId: Identifier = cellClassDef.fields.head.id
      val fieldId = convertedField(cell1.getType.asInstanceOf[ClassType], vFieldId).id
      val c1 = rec(cell1)
      val c2 = rec(cell2)
      val tmpId = rec(FreshIdentifier("tmp"))
      val tmpVd = CIR.ValDef(tmpId, rec(cellBaseType), false)
      val tmp = CIR.Binding(tmpVd)
      CIR.buildBlock(Seq(
        CIR.Decl(tmpVd, Some(CIR.FieldAccess(c2, fieldId))),
        CIR.Assign(CIR.FieldAccess(c2, fieldId), CIR.FieldAccess(c1, fieldId)),
        CIR.Assign(CIR.FieldAccess(c1, fieldId), tmp),
      ))


    case array @ FiniteArray(elems, base) =>
      val arrayType = CIR.ArrayType(rec(base), None)
      checkDefinedTypes(arrayType, array.getPos)
      val length = elems.size
      CIR.ArrayInit(CIR.ArrayAllocStatic(arrayType, length, Right(elems.map(rec))))

    case array @ LargeArray(elems, default, size, base) =>
      val arrayType = CIR.ArrayType(rec(base), None)
      checkDefinedTypes(arrayType, array.getPos)

      // Convert to VLA or normal array
      val alloc = rec(exprOps.simplifyArithmetic(size)) match {
        case CIR.Lit(L.Int32Lit(length)) =>
          // Optimisation for zero: don't generate values at all to speed up processing within GenC.
          val values = default match {
            case Int32Literal(0) | Int8Literal(0) => Left(CIR.Zero)
            case default => Right((0 until length.toInt) map { _ =>
              rec(exprOps.freshenLocals(default))
            })
          }
          CIR.ArrayAllocStatic(arrayType, length.toInt, values)

        case length =>
          if (arrayType.base.containsArray)
            reporter.fatalError(array.getPos, s"VLAs cannot have elements being/containing other array")

          val value = rec(default)
          CIR.ArrayAllocVLA(arrayType, length, value)
      }

      CIR.ArrayInit(alloc)

    case IfExpr(cond, thenn, NoTree(_)) => CIR.If(rec(cond), rec(thenn))
    case IfExpr(cond, thenn, elze) => CIR.IfElse(rec(cond), rec(thenn), rec(elze))

    case While(cond, body, _, _, _)     => CIR.While(rec(cond), rec(body))

    case LessThan(lhs, rhs)       => buildBinOp(lhs, O.LessThan, rhs)(e.getPos)
    case GreaterThan(lhs, rhs)    => buildBinOp(lhs, O.GreaterThan, rhs)(e.getPos)
    case LessEquals(lhs, rhs)     => buildBinOp(lhs, O.LessEquals, rhs)(e.getPos)
    case GreaterEquals(lhs, rhs)  => buildBinOp(lhs, O.GreaterEquals, rhs)(e.getPos)
    case Equals(lhs, rhs)         => buildBinOp(lhs, O.Equals, rhs)(e.getPos)
    case Not(Equals(lhs, rhs))    => buildBinOp(lhs, O.NotEquals, rhs)(e.getPos)

    case Not(rhs)                 => buildUnOp(O.Not, rhs)(e.getPos)
    case And(exprs)               => buildMultiOp(O.And, exprs)(e.getPos)
    case Or(exprs)                => buildMultiOp(O.Or, exprs)(e.getPos)

    case Plus(lhs, rhs)           => buildBinOp(lhs, O.Plus, rhs)(e.getPos)
    case Minus(lhs, rhs)          => buildBinOp(lhs, O.Minus, rhs)(e.getPos)
    case UMinus(rhs)              => buildUnOp(O.UMinus, rhs)(e.getPos)
    case Times(lhs, rhs)          => buildBinOp(lhs, O.Times, rhs)(e.getPos)
    case Division(lhs, rhs)       => buildBinOp(lhs, O.Div, rhs)(e.getPos)
    case Remainder(lhs, rhs)      => buildBinOp(lhs, O.Modulo, rhs)(e.getPos)
    case BVNot(rhs)               => buildUnOp(O.BNot, rhs)(e.getPos)
    case BVAnd(lhs, rhs)          => buildBinOp(lhs, O.BAnd, rhs)(e.getPos)
    case BVOr(lhs, rhs)           => buildBinOp(lhs, O.BOr, rhs)(e.getPos)
    case BVXor(lhs, rhs)          => buildBinOp(lhs, O.BXor, rhs)(e.getPos)
    case BVShiftLeft(lhs, rhs)    => buildBinOp(lhs, O.BLeftShift, rhs)(e.getPos)
    case BVAShiftRight(lhs, rhs)  => reporter.fatalError(e.getPos, "Operator >> is not supported by GenC")
    case BVLShiftRight(lhs, rhs)  => buildBinOp(lhs, O.BRightShift, rhs)(e.getPos)
    // GenC programs are verified with `--strict-arithmetic`, which requires the amount to be within the width
    case JVMShiftLeft(lhs, rhs)   => buildBinOp(lhs, O.BLeftShift, rhs)(e.getPos)
    case JVMAShiftRight(lhs, rhs) => reporter.fatalError(e.getPos, "Operator >> is not supported by GenC")
    case JVMLShiftRight(lhs, rhs) => buildBinOp(lhs, O.BRightShift, rhs)(e.getPos)

    case BVWideningCast(e, t)  => CIR.IntegralCast(rec(e), rec(t).asInstanceOf[CIR.PrimitiveType].primitive.asInstanceOf[PT.IntegralPrimitiveType])
    case BVNarrowingCast(e, t) => CIR.IntegralCast(rec(e), rec(t).asInstanceOf[CIR.PrimitiveType].primitive.asInstanceOf[PT.IntegralPrimitiveType])

    case BVUnsignedToSigned(e) =>
      val BVType(false, size) = e.getType: @unchecked
      CIR.IntegralCast(rec(e), rec(BVType(true, size)).asInstanceOf[CIR.PrimitiveType].primitive.asInstanceOf[PT.IntegralPrimitiveType])
    case BVSignedToUnsigned(e) =>
      val BVType(true, size) = e.getType: @unchecked
      CIR.IntegralCast(rec(e), rec(BVType(false, size)).asInstanceOf[CIR.PrimitiveType].primitive.asInstanceOf[PT.IntegralPrimitiveType])

    case MatchExpr(scrutinee, cases) => convertPatMap(scrutinee, cases)

    case IsInstanceOf(expr, ct: ClassType) if castNotSupported(ct) =>
      reporter.fatalError(e.getPos, s"Membership tests on abstract classes are not supported by GenC")

    case IsInstanceOf(expr, ct: ClassType) => CIR.IsA(rec(expr), CIR.ClassType(rec(ct)))

    case AsInstanceOf(expr, ct: ClassType) if castNotSupported(ct) =>
      reporter.fatalError(e.getPos, s"Cast to abstract classes are not supported by GenC")

    case AsInstanceOf(expr, ct: ClassType) => CIR.AsA(rec(expr), CIR.ClassType(rec(ct)))

    case Return(expr) => CIR.Return(rec(expr))

    case e =>
      reporter.fatalError(e.getPos, s"Expression `${e.asString}` (${e.getClass}) not handled by GenC component")
  }

}
