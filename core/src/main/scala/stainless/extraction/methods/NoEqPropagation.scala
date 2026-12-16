/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import scala.collection.mutable

/** Annotates `@noeq` the classes whose values cannot be compared with `==`, so that [[EqualityCheck]] only has
 *  to reject `==` on the `@noeq` types.
 *
 *  A class is `@noeq` if:
 *
 *    - it is annotated `@noeq` by the user;
 *    - it is not a case class: the JVM compares its values by reference, while Stainless would compare their
 *      fields (see [[EqualityCheck]] for the exceptions);
 *    - it or one of its ancestors overrides `equals`: the JVM calls it for `==`, while Stainless would compare the
 *      values structurally. [[UserEquality]], which runs before this phase, has replaced the `==` whose left
 *      operand is of such a class by a call to `equals`, so the flag only rules out the structural comparisons that
 *      are left: through a field, a tuple, a collection or a type parameter;
 *    - one of its fields reaches a `@noeq` type ([[NoEqTypes.reach]]): `Any`, a float type, an array, a `@noeq`
 *      type parameter (of the class itself, as in `Cell[@noeq T](var v: T)`) or type member, or a `@noeq`
 *      class, as comparing two values compares their fields;
 *    - one of its parents is `@noeq`: `@noeq` is inherited, so that a hierarchy is `@noeq` from the class that
 *      declares it down.
 *
 *  The last two rules are applied until no more class becomes `@noeq`. `@noeq` does not travel up the hierarchy:
 *  the values of a class may be instances of its descendants, so a `@noeq` class whose parent is not `@noeq` is
 *  rejected by [[EqualityCheck]], and the parent must be annotated. Heap references of the full imperative mode
 *  never become `@noeq`, as they are compared by identity.
 *
 *  The classes of a quotient hierarchy (a class extending `stainless.lang.Quotient` and its descendants) never
 *  become `@noeq` either, unless annotated so: `==` on them calls `eqv`, which the quotient encoding turns into the
 *  equality of an opaque sort (see [[QuotientLaws]] and [[innerfuns.QuotientEncoding]]).
 */
class NoEqPropagation(override val s: Trees)(override val t: s.type)(using override val context: inox.Context)
    extends ExtractionPipeline:
  self =>

  import s.*

  override def invalidate(id: Identifier): Unit = ()

  override def extract(symbols: s.Symbols): (t.Symbols, ExtractionSummary) =
    val noEq = new Propagation(symbols).noEqClasses
    val classes = symbols.classes.values.toSeq.map { cd =>
      if noEq(cd.id) && !(cd.flags contains NoEq) then
        new ClassDef(cd.id, cd.tparams, cd.parents, cd.fields, cd.flags :+ NoEq).copiedFrom(cd)
      else cd
    }
    (symbols.withClasses(classes), ExtractionSummary.NoSummary)

  private class Propagation(override val symbols: s.Symbols) extends NoEqTypes:
    override val trees: self.s.type = self.s
    import symbols.{*, given}

    override given printerOptions: PrinterOptions = PrinterOptions.fromSymbols(symbols, context)

    private val classes: Seq[ClassDef] = symbols.classes.values.toSeq.sortBy(cd => (cd.getPos, cd.id.name))

    private def isQuotient(cd: ClassDef): Boolean =
      (cd +: cd.ancestors.map(_.cd)).exists(_.flags.exists { case QuotientClass(_) => true; case _ => false })

    /** The classes that are `@noeq`, in the order in which they became so. */
    lazy val noEqClasses: mutable.LinkedHashSet[Identifier] =
      val noEq = mutable.LinkedHashSet.empty[Identifier]
      val candidates = classes.filterNot(cd => isHeapRef(cd.typed))
      val propagating = candidates.filterNot(isQuotient)
      candidates.foreach { cd =>
        if isNoEq(cd.flags) || (!isQuotient(cd) && (isPlain(cd.typed) || equalsOwner(cd.typed).isDefined)) then
          noEq += cd.id
      }

      val classReason: ClassType => Option[String] = ct => Option.when(noEq(ct.id))("")
      var changed = true
      while changed do
        changed = false
        propagating.filterNot(cd => noEq(cd.id)).foreach { cd =>
          val byField = cd.fields.exists(vd => fieldReason(cd, vd, classReason).isDefined)
          val byParent = cd.parents.exists(ct => noEq(ct.id))
          if byField || byParent then
            noEq += cd.id
            changed = true
        }
      noEq

object NoEqPropagation:
  def apply(tr: Trees)(using inox.Context): ExtractionPipeline {
    val s: tr.type
    val t: tr.type
  } =
    class Impl(override val s: tr.type, override val t: tr.type) extends NoEqPropagation(s)(t)
    new Impl(tr, tr)
