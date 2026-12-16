/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

/** Makes `==` call the `equals` method of the classes that override it, as the JVM does.
 *
 *  `a == b` becomes `a.equals(b)` when the class of the type of `a`, or one of its ancestors, overrides
 *  `equals(that: Any)`, and `a != b` becomes its negation, as the frontend extracts it as `!(a == b)`. This also
 *  holds in specifications and in ghost code. The call is a method invocation like any other: it is dispatched on
 *  the class of `a`, its body is unfolded unless the method is `@opaque` or `@extern`, and its specification is
 *  checked and used.
 *
 *  The other equalities are left alone, and they keep the structural equality of Inox. In particular, a `==`
 *  whose left operand only contains a value of such a class (in a field, a tuple or a collection), or may be one
 *  (a parent of the class), is not rewritten: [[EqualityCheck]], which runs after this phase, rejects it. So after
 *  both phases, no structural equality compares the values of a class that overrides `equals`.
 *
 *  With `--equals-laws` (the default), the phase also adds to each class that overrides `equals` three lemmas that
 *  state that this `equals` is reflexive, symmetric and transitive (see `equalsLaws`).
 *
 *  The phase runs before [[MethodLifting]], which lifts and dispatches the calls to `equals`.
 */
class UserEquality(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*
  import ast.SymbolIdentifier.unsafeToSymbolIdentifier

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    val rewriter = new Rewriter(using symbols)
    val functions = symbols.functions.values.toSeq.map(rewriter.transform)
    val laws =
      if context.options.findOptionOrDefault(optEqualsLaws) then
        symbols.classes.values.toSeq.sortBy(_.id).flatMap(equalsLaws(_)(using symbols))
      else Seq.empty
    (symbols.withFunctions(functions ++ laws), ExtractionSummary.NoSummary)

  private def isEquals(fd: FunDef): Boolean =
    fd.id.name == "equals" && fd.tparams.isEmpty && fd.params.map(_.tpe) == Seq(AnyType())

  /** The lemmas that state that the `equals` that the class `cd` overrides is an equivalence relation on the values
   *  of `cd`. They are methods of `cd` that nothing calls: only their verification conditions matter.
   *  {{{
   *  @opaque @pure @inlineOnce
   *  def lemmaEqualsReflexive(a: C): Unit = {
   *    unfold(a.equals(a))
   *  }.ensuring(_ => a == a)
   *
   *  @opaque @pure @inlineOnce
   *  def lemmaEqualsSymmetric(a1: C, a2: C): Unit = {
   *    unfold(a1.equals(a2))
   *    unfold(a2.equals(a1))
   *  }.ensuring(_ => a1 == a2 ==> a2 == a1)
   *
   *  @opaque @pure @inlineOnce
   *  def lemmaEqualsTransitive(a1: C, a2: C, a3: C): Unit = {
   *    unfold(a1.equals(a2))
   *    unfold(a2.equals(a3))
   *    unfold(a1.equals(a3))
   *  }.ensuring(_ => (a1 == a2 && a2 == a3) ==> a1 == a3)
   *  }}}
   *
   *  When the solver needs help, the user gives the proof as a method of `cd` with the name and the parameters of
   *  the lemma, such as `def lemmaEqualsSymmetric(a1: C, a2: C): Unit`: the lemma calls it after the `unfold`s.
   *  The statement of the lemma is still the one that is checked.
   */
  private def equalsLaws(cd: ClassDef)(using symbols: s.Symbols): Seq[FunDef] =
    val equalsOpt =
      if cd.flags contains OverridesEquals then cd.methods.flatMap(symbols.lookupFunction).find(isEquals) else None
    equalsOpt.toSeq.flatMap { equals =>
      val pos = equals.getPos
      val tpe = ClassType(cd.id, cd.typeArgs).setPos(pos)
      val unfoldId = symbols.functions.keys.collectFirst { case id @ ast.SymbolIdentifier("stainless.lang.unfold") => id }
      val libraryFlag = if cd.flags contains Library then Seq(Library) else Seq.empty

      // A call cannot take the same mutable object twice (see `imperative.AssignmentRewrite`), hence the copy
      def eq(a: ValDef, b: ValDef): Expr =
        val arg = if a == b && symbols.isMutableType(tpe) then FreshCopy(b.toVariable).setPos(pos) else b.toVariable
        MethodInvocation(a.toVariable, equals.id, Seq.empty, Seq(arg)).setPos(pos)

      def law(name: String, params: Seq[ValDef], unfolded: Seq[Expr], statement: Expr): FunDef =
        val unfolds = unfoldId.toSeq.flatMap { id =>
          unfolded.map(call => FunctionInvocation(id, Seq(BooleanType().setPos(pos)), Seq(call)).setPos(pos))
        }
        // The proof that the user wrote, if any: a method of the class with the name and the parameters of the lemma
        val proof = cd.methods.flatMap(symbols.lookupFunction)
          .find(fd => fd.id.name == name && fd.tparams.isEmpty && fd.params.map(_.tpe) == params.map(_.tpe))
          .map(fd => MethodInvocation(This(tpe).setPos(pos), fd.id, Seq.empty, params.map(_.toVariable)).setPos(pos))
        val body = (unfolds ++ proof).foldRight(UnitLiteral().setPos(pos): Expr) { (call, rest) =>
          Let(ValDef.fresh("unfolded", UnitType().setPos(pos)).setPos(pos), call, rest).setPos(pos)
        }
        new FunDef(
          ast.SymbolIdentifier(cd.id.unsafeToSymbolIdentifier.symbol.path.mkString(".") + "." + name),
          Seq.empty,
          params,
          UnitType().setPos(pos),
          Ensuring(
            body,
            Lambda(Seq(ValDef.fresh("res", UnitType().setPos(pos)).setPos(pos)), statement.setPos(pos)).setPos(pos)
          ).setPos(pos),
          Seq(IsMethodOf(cd.id), Final, Ghost, Opaque, IsPure, InlineOnce, Derived(Some(equals.id))) ++ libraryFlag
        ).setPos(pos)

      def param(name: String): ValDef = ValDef.fresh(name, tpe).setPos(pos)

      val a = param("a")
      val (a1, a2) = (param("a1"), param("a2"))
      val (b1, b2, b3) = (param("a1"), param("a2"), param("a3"))

      Seq(
        law("lemmaEqualsReflexive", Seq(a), Seq(eq(a, a)), eq(a, a)),
        law("lemmaEqualsSymmetric", Seq(a1, a2), Seq(eq(a1, a2), eq(a2, a1)), Implies(eq(a1, a2), eq(a2, a1))),
        law(
          "lemmaEqualsTransitive",
          Seq(b1, b2, b3),
          Seq(eq(b1, b2), eq(b2, b3), eq(b1, b3)),
          Implies(And(eq(b1, b2), eq(b2, b3)).setPos(pos), eq(b1, b3))
        )
      )
    }

  private class Rewriter(using symbols: s.Symbols) extends self.s.ConcreteOOSelfTreeTransformer(self.s, self.s):

    private val refEquals: Flag = Annotation(xlang.OuterIdentities.refEqualsAnnotation, Seq.empty)

    /** The `equals(that: Any)` method that the JVM calls to compare a value of type `tpe` with `==`: the one of the
     *  nearest class that overrides it, from the class of `tpe` up.
     */
    private def equalsMethod(tpe: Type): Option[Identifier] = tpe match
      case ct: ClassType =>
        ct.lookupClass.toSeq
          .flatMap(tcd => tcd +: tcd.ancestors)
          .filter(_.cd.flags contains OverridesEquals)
          .flatMap(_.cd.methods.flatMap(symbols.lookupFunction).find(isEquals))
          .headOption
          .map(_.id)
      case _ => None

    override def transform(e: Expr): Expr = e match
      // The comparisons of outer instances that `xlang.OuterIdentities` generates are reference equalities
      case Annotated(_, flags) if flags contains refEquals => e

      case Equals(lhs, rhs) =>
        val (nlhs, nrhs) = (transform(lhs), transform(rhs))
        equalsMethod(nlhs.getType) match
          case Some(id) => MethodInvocation(nlhs, id, Seq.empty, Seq(nrhs)).copiedFrom(e)
          case None => Equals(nlhs, nrhs).copiedFrom(e)

      case _ => super.transform(e)

/** Whether to check that the `equals` methods that classes override are equivalence relations. */
object optEqualsLaws extends inox.FlagOptionDef("equals-laws", true)

object UserEquality:
  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends UserEquality(s)(t)
    new Impl(tr, tr)
