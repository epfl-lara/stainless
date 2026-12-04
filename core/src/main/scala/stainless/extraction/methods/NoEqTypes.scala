/* Copyright 2009-2025 EPFL, Lausanne */

package stainless
package extraction
package methods

import scala.collection.mutable

import inox.collections.*

/** The `@noeq` types, whose values cannot be compared with `==`, shared by [[NoEqPropagation]] and
 *  [[EqualityCheck]].
 *
 *  A class, type parameter or type member is a `@noeq` type if it has the `NoEq` flag, and the built-in types
 *  `Any`, `Float`, `Double` and `Array` are `@noeq` types by definition, as they have no definition to flag, in
 *  the same way as `isMutableType` treats `@mutable`.
 */
private[methods] trait NoEqTypes:
  val trees: Trees
  import trees.*

  val symbols: trees.Symbols
  import symbols.{*, given}

  given printerOptions: PrinterOptions

  def isNoEq(flags: Seq[Flag]): Boolean = flags contains NoEq

  /** The type definition applied by a [[TypeApply]], if it can be found. */
  def typeDefOf(ta: TypeApply): Option[TypeDef] =
    scala.util.Try(ta.lookupTypeDef).toOption.flatten.filter(_.tparams.size == ta.tps.size)

  /** Is `tcd` a heap reference of the full imperative mode? Their identity is modelled, so they are compared
   *  soundly whatever their fields.
   */
  def isHeapRef(tcd: TypedClassDef): Boolean =
    (tcd +: tcd.ancestors).exists(_.cd.flags.exists(_.name == "anyHeapRef"))

  /** Does `tcd` hold an identity (see [[xlang.OuterIdentities]])? Its structural equality then compares the
   *  identities of the instances, as reference equality does.
   */
  def hasIdentity(tcd: TypedClassDef): Boolean =
    tcd.cd.fields.exists(vd => vd.id.name == xlang.OuterIdentities.identityFieldName && vd.flags.contains(Ghost))

  /** Is `tcd` a class whose values are compared by reference on the JVM, while Stainless would compare their
   *  fields?
   */
  def isPlain(tcd: TypedClassDef): Boolean =
    (tcd.cd.flags contains IsPlainClass) && !isHeapRef(tcd) && !hasIdentity(tcd)

  /** The class whose `equals` the JVM calls to compare values of `tcd` with `==`, if `tcd` or one of its ancestors
   *  overrides it. Stainless would compare the values structurally instead.
   */
  def equalsOwner(tcd: TypedClassDef): Option[ClassDef] =
    (tcd +: tcd.ancestors).map(_.cd).find(_.flags contains OverridesEquals)

  private val reachCache = MutableOrderedMap.empty[Type, Seq[(Type, Option[String])]]

  /** The leaf types reached from a type by structural equality, each with a description of where it lies
   *  (`None` for the type itself). A class type is a leaf: whether its values can be compared is given by its
   *  flag, which [[NoEqPropagation]] sets from its fields and descendants. Its type arguments are not reached: a
   *  type parameter that is not `@noeq` is only instantiated with types that are not `@noeq` either, and a class
   *  with a field of a `@noeq` type parameter is `@noeq`. Heap references of the full imperative mode are
   *  compared by identity, so they are not leaves.
   */
  def reach(tpe: Type): Seq[(Type, Option[String])] = reachCache.getOrElseUpdate(
    tpe, {
      val seen = mutable.LinkedHashSet.empty[Type]
      val leaves = mutable.ListBuffer.empty[(Type, Option[String])]

      def go(tpe: Type, where: Option[String]): Unit = if seen.add(tpe) then
        tpe match
          case ct: ClassType => if !ct.lookupClass.exists(isHeapRef) then leaves += ((ct, where))
          case ADTType(id, tps) =>
            lookupSort(id).foreach { sort =>
              sort.typed(tps).constructors.foreach { cons =>
                cons.fields.foreach { vd =>
                  go(vd.tpe, Some(s"the field `${vd.id.name}` of `${cons.id.name}`"))
                }
              }
            }
          case TupleType(tps) =>
            tps.zipWithIndex.foreach { case (tp, i) =>
              go(tp, Some(s"the component ${i + 1} of `${tpe.asString}`"))
            }
          case SetType(base) => go(base, Some(s"the elements of `${tpe.asString}`"))
          case BagType(base) => go(base, Some(s"the elements of `${tpe.asString}`"))
          // Arrays are compared by reference on the JVM, so their elements are not reached
          case ArrayType(_) => leaves += ((tpe, where))
          case MapType(from, to) =>
            go(from, Some(s"the keys of `${tpe.asString}`"))
            go(to, Some(s"the values of `${tpe.asString}`"))
          case MutableMapType(from, to) =>
            go(from, Some(s"the keys of `${tpe.asString}`"))
            go(to, Some(s"the values of `${tpe.asString}`"))
          case RefinementType(vd, _) => go(vd.tpe, where)
          case pi: PiType => go(pi.getType, where)
          case sigma: SigmaType => go(sigma.getType, where)
          case FunctionType(_, _) => ()
          case ta: TypeApply if typeDefOf(ta).exists(!_.isAbstract) => go(ta.resolve, where)
          case other => leaves += ((other, where))

      go(tpe, None)
      leaves.toSeq
    }
  )

  /** Why `tpe` is a `@noeq` type, if it is one. Whether a class is one, and why, is given by `classReason`. */
  def noEqReason(tpe: Type, classReason: ClassType => Option[String]): Option[String] = tpe match
    case AnyType() => Some("equality on `Any` is not supported")
    case fp: FPType =>
      val name = s"`${fp.asString}`"
      Some(s"$name values can only be compared directly, by a `==` whose operands are both of type $name")
    case ArrayType(_) => Some("arrays are compared by reference on the JVM")
    case ct: ClassType => classReason(ct)
    case tp: TypeParameter if isNoEq(tp.flags) => Some(s"the type parameter `${tp.id.name}` is annotated `@noeq`")
    case ta: TypeApply =>
      typeDefOf(ta).filter(td => isNoEq(td.flags)).map(td => s"the type member `${td.id.name}` is annotated `@noeq`")
    case _ => None

  /** The name of a type in the errors: a type parameter is named without its flags, and a type member by its
   *  definition.
   */
  def typeName(tpe: Type): String = tpe match
    case tp: TypeParameter => tp.id.name
    case ta: TypeApply => typeDefOf(ta).fold(ta.asString)(_.id.name)
    case _ => tpe.asString

  /** How a value of a type relates to a leaf of the type: a value of type `Any` may be of any type, while the
   *  other leaves are the types of the values.
   */
  def of(leaf: Type): String = if leaf == AnyType() then "may be of type" else "is of type"

  /** Why the field `vd` of the class `cd` makes the class a `@noeq` type, if it does: the first `@noeq` type
   *  that it reaches. A `@noeq` type parameter of the class counts too: comparing two values of the class would
   *  compare values of that type parameter, which is what `@noeq` rules out.
   */
  def fieldReason(cd: ClassDef, vd: ValDef, classReason: ClassType => Option[String]): Option[String] =
    unsafe(vd.tpe, classReason).map(why =>
      s"the field `${vd.id.name}` of `${cd.id.name}` ${of(vd.tpe)} `${typeName(vd.tpe)}`, and $why"
    )

  /** Why `==` on values of type `tpe` is not supported, if it is not: the first `@noeq` type reached. */
  def unsafe(tpe: Type, classReason: ClassType => Option[String]): Option[String] =
    reach(tpe).view.flatMap { (leaf, where) =>
      noEqReason(leaf, classReason).map(why => where.fold(why)(w => s"$w ${of(leaf)} `${typeName(leaf)}`, and $why"))
    }.headOption
