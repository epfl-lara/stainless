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
 *  A call cannot take the same mutable object twice (see `imperative.AssignmentRewrite`), so `a == a` on a
 *  mutable class compares `a` with a copy of it.
 *
 *  The phase runs before [[MethodLifting]], which lifts and dispatches the calls to `equals`.
 */
class UserEquality(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    val rewriter = new Rewriter(using symbols)
    val functions = symbols.functions.values.toSeq.map(rewriter.transform)
    (symbols.withFunctions(functions), ExtractionSummary.NoSummary)

  private def isEquals(fd: FunDef): Boolean =
    fd.id.name == "equals" && fd.tparams.isEmpty && fd.params.map(_.tpe) == Seq(AnyType())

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

    // Whether the rewriter is within a type, whose refinements are specifications
    private var inType: Boolean = false

    override def transform(tpe: Type): Type =
      val old = inType
      inType = true
      try super.transform(tpe) finally inType = old

    override def transform(e: Expr): Expr = e match
      // The comparisons of outer instances that `xlang.OuterIdentities` generates are reference equalities
      case Annotated(_, flags) if flags contains refEquals => e

      case Equals(lhs, rhs) =>
        val (nlhs, nrhs) = (transform(lhs), transform(rhs))
        equalsMethod(nlhs.getType) match
          case Some(id) =>
            // A call cannot take the same mutable object twice. The types are not checked for aliasing, and the
            // imperative phases do not eliminate the fresh copies within them
            val aliased = !inType && nlhs == nrhs && symbols.isMutableType(nrhs.getType)
            val arg = if aliased then FreshCopy(nrhs).copiedFrom(nrhs) else nrhs
            MethodInvocation(nlhs, id, Seq.empty, Seq(arg)).copiedFrom(e)
          case None => Equals(nlhs, nrhs).copiedFrom(e)

      case _ => super.transform(e)

object UserEquality:
  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends UserEquality(s)(t)
    new Impl(tr, tr)
