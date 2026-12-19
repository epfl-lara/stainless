package stainless
package genc
package ir

import scala.collection.mutable.LinkedHashSet

import inox.utils.UniqueCounter

/** Names for the definitions that a pass adds to a program: variables, labels,
 *  functions, types and constants.
 *
 *  A fresh name is `base_n`, where `n` counts from 0 for each `base` and skips
 *  the numbers that give a name reserved with `reserve`. A definition can also
 *  have a name of its own, as long as the program does not use it (see
 *  `unused`).
 */
// Lean checks the resulting names (Fresh and Staging in proofs/genc/GenC/TailRec/Frame.lean).
private[genc] final class FreshNames[S <: IR](val ir: S):
  import ir.{ClassDef, FunDef, Prog, Type, TypeDefType, ValDef}

  private val reserved = LinkedHashSet[String]()

  private val counter = new UniqueCounter[String]()

  /** Reserves the names of the functions, the classes, the type aliases and the
   *  variables of `prog`, so that a fresh name cannot capture one of them.
   */
  def reserve(prog: Prog): Unit =
    val collector = new Visitor[ir.type](ir):
      override protected def visit(fd: FunDef): Unit = reserved += fd.id

      override protected def visit(cd: ClassDef): Unit = reserved += cd.id

      override protected def visit(vd: ValDef): Unit = reserved += vd.id

      override protected def visit(typ: Type): Unit = typ match
        case TypeDefType(_, alias, _, _) => reserved += alias
        case _ => ()
    collector(prog)

  /** A name that starts with `base`, different from the reserved names and from
   *  the names that this object already returned.
   */
  def apply(base: String): String =
    var name = s"${base}_${counter.next(base)}"
    while !reserved.add(name) do name = s"${base}_${counter.next(base)}"
    name

  /** `name` itself when it differs from the reserved names and from the names
   *  that this object already returned, and else a fresh name that starts with
   *  `name`.
   */
  def unused(name: String): String = if reserved.add(name) then name else apply(name)
