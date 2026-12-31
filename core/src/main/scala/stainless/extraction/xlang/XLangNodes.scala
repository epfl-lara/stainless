/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package extraction
package xlang

import inox.collections.*
import stainless.termination.TerminationReport
import scala.deriving.Mirror
import scala.reflect.ClassTag

/** The vocabulary of version 1. Each tag has exactly one constructor, even when
  * an SMT solver could infer the distinction. Case class fields are in constructor
  * order. The same registry drives printing and reading, without class loading or
  * reflection on names supplied by the input.
  */
private[xlang] object XLangNodes {
  import trees.*
  import XLangReader.{Fields, given}

  case class Node(tag: String, cls: Class[?], fields: Any => Product, read: XLangReader => Any,
                  singleton: Boolean = false)

  private def node[A <: Product : ClassTag](tag: String)
      (using m: Mirror.ProductOf[A], fields: Fields[m.MirroredElemTypes]): Node =
    Node(tag, summon[ClassTag[A]].runtimeClass, _.asInstanceOf[A], in => m.fromProduct(fields(in)))

  private def constant(tag: String, value: AnyRef): Node =
    Node(tag, value.getClass, _ => EmptyTuple, _ => value, singleton = true)

  private def custom[A: ClassTag, T <: scala.Tuple : Fields](tag: String)(get: A => T)(make: T => A): Node =
    Node(tag, summon[ClassTag[A]].runtimeClass, x => get(x.asInstanceOf[A]), in => make(summon[Fields[T]](in)))

  private def definitions = Seq(
    custom[ValDef, (Identifier, Type, Seq[Flag])]("val")(v => (v.id, v.tpe, v.flags)) {
      (id, tpe, flags) => ValDef(id, tpe, flags)
    },
    custom[TypeParameterDef, Tuple1[TypeParameter]]("type-param")(p => Tuple1(p.tp))(t => TypeParameterDef(t._1)),
    custom[FunDef, (Identifier, Seq[TypeParameterDef], Seq[ValDef], Type, Expr, Seq[Flag])]("define-fun")(
      f => (f.id, f.tparams, f.params, f.returnType, f.fullBody, f.flags)) {
      (id, tps, ps, rt, body, flags) => new FunDef(id, tps, ps, rt, body, flags)
    },
    custom[ClassDef, (Identifier, Seq[TypeParameterDef], Seq[ClassType], Seq[ValDef], Seq[Flag])]("define-class")(
      c => (c.id, c.tparams, c.parents, c.fields, c.flags)) {
      (id, tps, parents, fields, flags) => new ClassDef(id, tps, parents, fields, flags)
    },
    custom[TypeDef, (Identifier, Seq[TypeParameterDef], Type, Seq[Flag])]("define-type")(
      t => (t.id, t.tparams, t.rhs, t.flags)) {
      (id, tps, rhs, flags) => new TypeDef(id, tps, rhs, flags)
    },
    custom[ADTSort, (Identifier, Seq[TypeParameterDef], Seq[ADTConstructor], Seq[Flag])]("declare-datatype")(
      s => (s.id, s.tparams, s.constructors, s.flags)) {
      (id, tps, cons, flags) => new ADTSort(id, tps, cons, flags)
    },
    custom[ADTConstructor, (Identifier, Identifier, Seq[ValDef])]("constructor")(c => (c.id, c.sort, c.fields)) {
      (id, sort, fields) => new ADTConstructor(id, sort, fields)
    },
    custom[Outer, Tuple1[FunDef]]("outer")(f => Tuple1(f.fd))(t => Outer(t._1)),
    custom[Inner, Tuple1[LocalFunDef]]("inner")(f => Tuple1(f.fd))(t => Inner(t._1)),
    constant("uncached", Uncached),
    constant("unknown", TerminationReport.Unknown),
    constant("terminating", TerminationReport.Terminating),
    constant("non-terminating", TerminationReport.NonTerminating),
  )

  private def expressions = Seq(
    node[Assume]("assume"),
    node[Variable]("var"),
    node[Let]("let"),
    node[Application]("apply"),
    node[Lambda]("lambda"),
    node[Forall]("forall"),
    node[FunctionInvocation]("call"),
    node[UninterpretedCall]("uninterpreted-call"),
    node[IfExpr]("ite"),
    node[ADT]("adt"),
    node[IsConstructor]("is-constructor"),
    node[ADTSelector]("adt-selector"),
    node[Tuple]("tuple"),
    node[TupleSelect]("tuple-select"),
    node[StringConcat]("str.++"),
    node[SubString]("str.substr"),
    node[StringLength]("str.len"),
    node[CharLiteral]("char"),
    node[BVLiteral]("bv"),
    node[IntegerLiteral]("int"),
    node[FractionLiteral]("fraction-literal"),
    node[BooleanLiteral]("bool"),
    node[StringLiteral]("string"),
    node[UnitLiteral]("unit-literal"),
    node[GenericValue]("generic-value"),
    node[FPLiteral]("fp"),
    constant("round-toward-zero", RoundTowardZero),
    constant("round-toward-positive", RoundTowardPositive),
    constant("round-toward-negative", RoundTowardNegative),
    constant("round-nearest-ties-to-even", RoundNearestTiesToEven),
    constant("round-nearest-ties-to-away", RoundNearestTiesToAway),
    node[Equals]("="),
    node[And]("and"),
    node[Or]("or"),
    node[Implies]("=>"),
    node[Not]("not"),
    node[Plus]("+"),
    node[Minus]("-"),
    node[UMinus]("neg"),
    node[Times]("*"),
    node[Division]("jvm-div"),
    node[Remainder]("jvm-rem"),
    node[Modulo]("mod"),
    node[LessThan]("<"),
    node[GreaterThan](">"),
    node[LessEquals]("<="),
    node[GreaterEquals](">="),
  )

  private def arithmetic = Seq(
    node[BVNot]("bvnot"),
    node[BVAnd]("bvand"),
    node[BVOr]("bvor"),
    node[BVXor]("bvxor"),
    node[BVShiftLeft]("bvshl"),
    node[BVAShiftRight]("bvashr"),
    node[BVLShiftRight]("bvlshr"),
    node[BVNarrowingCast]("bv-narrowing-cast"),
    node[BVWideningCast]("bv-widening-cast"),
    node[BVUnsignedToSigned]("bv-unsigned-to-signed"),
    node[BVSignedToUnsigned]("bv-signed-to-unsigned"),
    node[BVToInt]("bv-to-int"),
    node[IntToBV]("int-to-bv"),
    node[FPAdd]("fp.add"),
    node[FPSub]("fp.sub"),
    node[FPMul]("fp.mul"),
    node[FPDiv]("fp.div"),
    node[FPCast]("fp-cast"),
    node[FPFromBinary]("fp-from-binary"),
    node[FPToBV]("fp-to-bv"),
    node[FPToReal]("fp-to-real"),
    node[FPAbs]("fp.abs"),
    node[Sqrt]("fp.sqrt"),
    node[FPUMinus]("fp.neg"),
    node[FPFMA]("fp.fma"),
    node[FPMax]("fp.max"),
    node[FPMin]("fp.min"),
    node[FPRound]("fp.round"),
    node[FPEquals]("fp.eq"),
    node[FPLessThan]("fp-less-than"),
    node[FPGreaterThan]("fp-greater-than"),
    node[FPLessEquals]("fp-less-equals"),
    node[FPGreaterEquals]("fp-greater-equals"),
    node[FPIsZero]("fp-is-zero"),
    node[FPIsInfinite]("fp-is-infinite"),
    node[FPIsNaN]("fp-is-nan"),
    node[FPIsPositive]("fp-is-positive"),
    node[FPIsNegative]("fp-is-negative"),
    node[FPIsNormal]("fp-is-normal"),
    node[FPIsSubnormal]("fp-is-subnormal"),
  )

  private def collections = Seq(
    node[FiniteSet]("finite-set"),
    node[SetAdd]("set-add"),
    node[ElementOfSet]("element-of-set"),
    node[SubsetOf]("subset-of"),
    node[SetIntersection]("set-intersection"),
    node[SetUnion]("set-union"),
    node[SetDifference]("set-difference"),
    node[FiniteBag]("finite-bag"),
    node[BagAdd]("bag-add"),
    node[MultiplicityInBag]("multiplicity-in-bag"),
    node[BagIntersection]("bag-intersection"),
    node[BagUnion]("bag-union"),
    node[BagDifference]("bag-difference"),
    node[FiniteMap]("finite-map"),
    node[MapApply]("map-apply"),
    node[MapUpdated]("map-updated"),
    node[MapMerge]("map-merge"),
  )

  private def types = Seq(
    constant("untyped", Untyped),
    node[BooleanType]("Bool"),
    node[PropType]("Prop"),
    node[UnitType]("Unit"),
    node[CharType]("Char"),
    node[IntegerType]("Int"),
    node[RealType]("Real"),
    node[StringType]("String"),
    node[BVType]("BitVec"),
    node[TypeParameter]("type-var"),
    node[TupleType]("tuple-type"),
    node[SetType]("set-type"),
    node[BagType]("bag-type"),
    node[MapType]("map-type"),
    node[FunctionType]("->"),
    node[ADTType]("adt-type"),
    node[RefinementType]("refinement-type"),
    node[PiType]("pi-type"),
    node[SigmaType]("sigma-type"),
    node[FPType]("FloatingPoint"),
    constant("rounding-mode", RoundingMode),
    node[HasADTInvariant]("has-adt-invariant"),
    node[IsQuotient]("is-quotient"),
    node[Annotation]("annotation"),
  )

  private def stainless = Seq(
    node[NoTree]("no-tree"),
    node[Choose]("choose"),
    node[Error]("error"),
    node[Require]("require"),
    node[Annotated]("!"),
    node[Ensuring]("ensuring"),
    node[Assert]("assert"),
    node[MatchExpr]("match"),
    node[MatchCase]("match-case"),
    node[WildcardPattern]("wildcard-pattern"),
    node[ADTPattern]("adt-pattern"),
    node[TuplePattern]("tuple-pattern"),
    node[LiteralPattern[Any]]("literal-pattern"),
    node[UnapplyPattern]("unapply-pattern"),
    node[AlternativePattern]("alternative-pattern"),
    node[RefinementPattern]("refinement-pattern"),
    node[FiniteArray]("finite-array"),
    node[LargeArray]("large-array"),
    node[ArraySelect]("array-select"),
    node[ArrayUpdated]("array-updated"),
    node[ArrayLength]("array-length"),
    node[SizedADT]("sized-adt"),
    node[Passes]("passes"),
    node[Max]("max"),
    node[JVMShiftLeft]("jvm-shl"),
    node[JVMAShiftRight]("jvm-ashr"),
    node[JVMLShiftRight]("jvm-lshr"),
    node[ArrayType]("array-type"),
    node[RecursiveType]("recursive-type"),
    node[ValueType]("value-type"),
    node[AnnotatedType]("annotated-type"),
  )

  private def flags = Seq(
    constant("extern", Extern),
    constant("opaque", Opaque),
    constant("drop-vcs", DropVCs),
    constant("library", Library),
    node[Derived]("derived"),
    node[IsField]("is-field"),
    node[IsUnapply]("is-unapply"),
    node[ClassParamInit]("class-param-init"),
    constant("drop-conjunct", DropConjunct),
    constant("split-vc", SplitVC),
    node[SizeOf]("size-of"),
    node[QuotientClass]("quotient-class"),
    node[QuotientMember]("quotient-member"),
    node[TerminationStatus]("termination-status"),
    constant("partial-eval", PartialEval),
    constant("law", Law),
    constant("ghost", Ghost),
    constant("private", Private),
    constant("final", Final),
    node[Decreases]("decreases"),
    constant("erasable", Erasable),
    node[IndexedAt]("indexed-at"),
    constant("wrapping", Wrapping),
    constant("synthetic", Synthetic),
    constant("inline-invariant", InlineInvariant),
    constant("lazy", Lazy),
    constant("template", Template),
    constant("check-sat-precondition", CheckSatPrecondition),
    node[RequireWitness]("require-witness"),
    constant("trace-induct", TraceInduct),
    constant("induct", Induct),
    constant("mk-test", MkTest),
    constant("inline", Inline),
    constant("inline-once", InlineOnce),
  )

  private def imperative = Seq(
    node[LocalFunDef]("local-fun-def"),
    node[LetRec]("let-rec"),
    node[ApplyLetRec]("apply-let-rec"),
    node[Block]("block"),
    node[LetVar]("let-var"),
    node[Assignment]("assign"),
    node[FieldAssignment]("field-assign"),
    node[While]("while"),
    node[ArrayUpdate]("array-update"),
    node[Old]("old"),
    node[SameAs]("same-as"),
    node[BoolBitwiseAnd]("bool-bitwise-and"),
    node[BoolBitwiseOr]("bool-bitwise-or"),
    node[BoolBitwiseXor]("bool-bitwise-xor"),
    constant("is-var", IsVar),
    constant("is-mutable", IsMutable),
    constant("is-internally-mutable", IsInternallyMutable),
    node[IsObservationallyEquivalent]("is-observationally-equivalent"),
    constant("is-pure", IsPure),
    node[Snapshot]("snapshot"),
    node[MutableMapType]("mutable-map-type"),
    node[MutableMapWithDefault]("mutable-map-with-default"),
    node[MutableMapApply]("mutable-map-apply"),
    node[MutableMapUpdate]("mutable-map-update"),
    node[MutableMapUpdated]("mutable-map-updated"),
    node[MutableMapDuplicate]("mutable-map-duplicate"),
    node[Swap]("swap"),
    node[CellSwap]("cell-swap"),
    node[FreshCopy]("fresh-copy"),
    node[Reads]("reads"),
    node[Modifies]("modifies"),
  )

  private def classes = Seq(
    node[ClassConstructor]("class-constructor"),
    node[ClassSelector]("class-selector"),
    node[IsInstanceOf]("is-instance-of"),
    node[AsInstanceOf]("as-instance-of"),
    node[ClassPattern]("class-pattern"),
    node[InstanceOfPattern]("instance-of-pattern"),
    node[ClassType]("class-type"),
    node[AnyType]("any-type"),
    node[NothingType]("nothing-type"),
    node[TypeBounds]("type-bounds"),
    constant("is-invariant", IsInvariant),
    constant("is-abstract", IsAbstract),
    constant("is-sealed", IsSealed),
    node[Bounds]("bounds"),
    node[Variance]("variance"),
    constant("is-case-object", IsCaseObject),
    constant("is-extensible", IsExtensible),
    constant("is-open", IsOpen),
    constant("is-placeholder", IsPlaceholder),
    constant("is-plain-class", IsPlainClass),
    constant("overrides-equals", OverridesEquals),
    node[TypeSelect]("type-select"),
    node[TypeApply]("type-apply"),
    node[IsTypeMemberOf]("is-type-member-of"),
    node[LetClass]("let-class"),
    node[LocalClassDef]("local-class-def"),
    node[LocalMethodDef]("local-method-def"),
    node[LocalMethodInvocation]("local-method-invocation"),
    node[LocalClassConstructor]("local-class-constructor"),
    node[LocalClassSelector]("local-class-selector"),
    node[LocalClassType]("local-class-type"),
    node[LocalThis]("local-this"),
    node[LocalTypeDef]("local-type-def"),
    node[Throwing]("throwing"),
    node[Throw]("throw"),
    node[Try]("try"),
    node[Return]("return"),
    node[This]("this"),
    node[Super]("super"),
    node[MethodInvocation]("method-call"),
    node[IsMethodOf]("is-method-of"),
    node[IsAccessor]("is-accessor"),
    constant("value-class", ValueClass),
    constant("no-eq", NoEq),
    constant("ignore", Ignore),
    constant("genc-visible", GencVisible),
    node[FieldDefPosition]("field-def-position"),
    node[Import]("import"),
    node[UnitDef]("unit-def"),
    node[ModuleDef]("module"),
    node[UnknownType]("unknown-type"),
    constant("strict-bv", StrictBV),
    node[PathType]("path-type"),
    node[RefEquals]("ref-equals"),
    node[PathClassConstructor]("path-class-constructor"),
    node[PathClassPattern]("path-class-pattern"),
    node[IsMemberOf]("is-member-of"),
    constant("is-object", IsObject),
    constant("is-trait", IsTrait),
    node[SelfType]("self-type"),
  )

  private val all = definitions ++ expressions ++ arithmetic ++ collections ++ types ++ stainless ++ flags ++ imperative ++ classes
  val byTag = all.map(n => n.tag -> n).toOrderedMap
  val byClass = all.map(n => n.cls -> n).toOrderedMap
  require(byTag.size == all.size && byClass.size == all.size, "duplicate XLang registration")
}
