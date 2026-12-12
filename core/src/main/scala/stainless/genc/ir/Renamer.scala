/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package genc
package ir

import IRs.CIR

/** Applies `rename` to each identifier of a program: those of the functions,
 *  the classes, the type aliases, the variables and the fields.
 *
 *  `Scala2IR` translates a program with provisional identifiers, and uses this
 *  transformer to give it the names that it chooses once the program is known.
 */
private[genc] final class Renamer(rename: CIR.Id => CIR.Id) extends Transformer(CIR, CIR), NoEnv:
  import from.{ClassDef, Expr, FieldAccess, FunDef, Type, TypeDefType, ValDef}

  override protected def recImpl(fd: FunDef)(using Env): to.FunDef =
    val renamed: to.FunDef =
      to.FunDef(rename(fd.id), rec(fd.returnType), fd.ctx.map(rec), fd.params.map(rec), null, fd.isExported, fd.isPure)
    registerFunction(fd, renamed)
    renamed.body = rec(fd.body)
    renamed

  override protected def recImpl(cd: ClassDef, parent: Option[to.ClassDef])(using Env): to.ClassDef =
    val fields: Seq[(to.ValDef, Seq[DeclarationMode])] = cd.fields.map((vd, modes) => (rec(vd), modes))
    to.ClassDef(rename(cd.id), parent, fields, cd.isAbstract, cd.isExported, cd.isPacked)

  override protected def rec(vd: ValDef)(using Env): to.ValDef =
    to.ValDef(rename(vd.id), rec(vd.typ), vd.isVar)

  override protected def recImpl(e: Expr)(using env: Env): (to.Expr, Env) = e match
    case FieldAccess(objekt, fieldId) => to.FieldAccess(rec(objekt), rename(fieldId)) -> env
    case _ => super.recImpl(e)

  override protected def rec(typ: Type)(using Env): to.Type = typ match
    case TypeDefType(original, alias, include, exprt) => to.TypeDefType(rename(original), alias, include, exprt)
    case _ => super.rec(typ)
