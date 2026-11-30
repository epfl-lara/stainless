/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import inox.collections.*

import inox.transformers.{TransformerOp, TransformerWithExprOp, TransformerWithTypeOp}

trait SymbolOps extends TypeOps with oo.SymbolOps { self =>
  import trees._
  import symbols.{given, _}

  override protected def transformerWithPC[P <: PathLike[P]](
    path: P,
    theExprOp: (Expr, P, TransformerOp[Expr, P, Expr]) => Expr,
    theTypeOp: (Type, P, TransformerOp[Type, P, Type]) => Type
  )(using PathProvider[P]): StainlessTransformerWithPC[P] = {
    class Impl(override val s: self.trees.type,
               override val t: self.trees.type,
               override val symbols: self.symbols.type)
              (using override val pp: PathProvider[P])
      extends StainlessTransformerWithPC[P](s, t, symbols)
         with imperative.TransformerWithPC
         with TransformerWithExprOp
         with TransformerWithTypeOp {
      override protected def exprOp(expr: s.Expr, env: Env, op: TransformerOp[s.Expr, Env, t.Expr]): t.Expr = {
        theExprOp(expr, env, op)
      }

      override protected def typeOp(ty: s.Type, env: Env, op: TransformerOp[s.Type, Env, t.Type]): t.Type = {
        theTypeOp(ty, env, op)
      }
    }

    new Impl(self.trees, self.trees, self.symbols)
  }

  // TODO: Add cache
  def classForField(ct: ClassType, id: Identifier): Option[TypedClassDef] = {
    val related = (ct.tcd +: ct.tcd.ancestors).flatMap(tcd => tcd +: tcd.descendants).toOrderedSet
    related.collectFirst { case tcd if tcd.fields.exists(_.id == id) => tcd }
  }

  def getClassField(ct: ClassType, id: Identifier): Option[ValDef] = {
    classForField(ct, id).flatMap(_.fields.find(_.id == id))
  }

  def isMutableType(tpe: Type): Boolean = {
    isMutableType(tpe, mutableClasses, OrderedSet())
  }

  def isImmutableExpression(e: Expr): Boolean = {
    val immutableVariables = exprOps.variablesOf(e).forall(variable => !variable.flags.contains(IsVar) && !isMutableType(variable.tpe))
    val callFree = !exprOps.exists { case _: FunctionInvocation | _: Application | _: ApplyLetRec => true; case _ => false }(e)

    immutableVariables && callFree
  }

  def containsMutableType(e: Expr): Boolean =
    exprOps.exists(sub => isMutableType(sub.getType))(e)

  def isMutableClassType(ct: ClassType): Boolean = {
    isMutableClassType(ct, mutableClasses, OrderedSet())
  }

  @inline def mutableClasses: Set[Identifier] = _mutableClasses.get
  private val _mutableClasses = inox.utils.Lazy({
    val initialClasses = symbols.classes.values.filter { cd =>
      cd.fields.exists(_.flags contains IsVar)
    }.map(_.id).toOrderedSet

    def freeClassDefType(cd: ClassDef): ClassType =
      cd.typed(cd.tparams.map { tparam =>
        tparam.tp.freshen match {
          case t @ TypeParameter(id, flags) =>
            TypeParameter(id, flags.filterNot(_ == IsMutable)).copiedFrom(t)
        }
      }).toType

    inox.utils.fixpoint[Set[Identifier]] { mutableClasses =>
      mutableClasses ++
      symbols.classes.collect {
        case (id, cd) if isMutableClassType(freeClassDefType(cd), mutableClasses, OrderedSet()) => id
      } ++
      mutableClasses.flatMap { id =>
        val cd = symbols.getClass(id)
        cd.ancestors.map(_.id).toOrderedSet ++ cd.descendants.map(_.id).toOrderedSet
      }
    } (initialClasses)
  })

  private def isMutableClassType(ct: ClassType, mutableClasses: Set[Identifier], visited: Set[Identifier]): Boolean = {
    mutableClasses.contains(ct.id) || (!visited(ct.id) && ct.tcd.fields.exists { vd =>
      vd.flags.contains(IsVar) || isMutableType(vd.getType, mutableClasses, visited + ct.id)
    })
  }

  private def isMutableType(tpe: Type, mutableClasses: Set[Identifier], visited: Set[Identifier]): Boolean = tpe match {
    case _ if tpe == Untyped => true
    case tp: TypeParameter => tp.flags contains IsMutable
    case TypeBounds(NothingType(), AnyType(), flags) => flags contains IsMutable
    case any: AnyType => true
    case arr: ArrayType => true
    case map: MutableMapType => true
    case ft: FunctionType => false
    case pt: PiType => false
    // The base type of a RefinementType is hidden inside its ValDef, so the
    // generic NAryType case would not see it (RefinementType deconstructs with no sub-types).
    case RefinementType(vd, _) => isMutableType(vd.tpe, mutableClasses, visited)
    case SigmaType(params, to) => (params.map(_.tpe) :+ to).exists(isMutableType(_, mutableClasses, visited))
    case ct: ClassType => isMutableClassType(ct, mutableClasses, visited)
    case adt: ADTType => isMutableADTType(adt, mutableClasses, visited)
    case ta: TypeApply if ta.isAbstract => ta.getTypeDef.flags contains IsMutable
    case ta: TypeApply => isMutableType(ta.getType, mutableClasses, visited)
    case NAryType(tps, _) => tps.exists(isMutableType(_, mutableClasses, visited))
  }

  /** Whether a value of type `tpe` may contain a function value (a lambda), e.g. in one of its fields.
   *  Conservative: true for `Any` and abstract type members. A type parameter is false: a lambda
   *  created in a generic function doesn't have the type of one of its type parameters. */
  def canContainFunction(tpe: Type): Boolean = canContainFunction(tpe, OrderedSet())

  private def canContainFunction(tpe: Type, visited: Set[Identifier]): Boolean = tpe match {
    case _ if tpe == Untyped => true
    case _: FunctionType | _: PiType => true
    case _: AnyType => true
    case _: TypeParameter | _: TypeBounds => false
    case RefinementType(vd, _) => canContainFunction(vd.tpe, visited)
    case SigmaType(params, to) => (params.map(_.tpe) :+ to).exists(canContainFunction(_, visited))
    case ct: ClassType =>
      // A value of a class type can be of any of its subclasses
      !visited(ct.id) && (ct.tcd +: ct.tcd.descendants).exists { tcd =>
        tcd.fields.exists(vd => canContainFunction(vd.getType, visited + ct.id + tcd.id))
      }
    case adt: ADTType =>
      !visited(adt.id) && adt.getSort.constructors.exists(_.fields.exists(vd => canContainFunction(vd.getType, visited + adt.id)))
    case ta: TypeApply if ta.isAbstract => true
    case ta: TypeApply => canContainFunction(ta.getType, visited)
    case NAryType(tps, _) => tps.exists(canContainFunction(_, visited))
  }

  private def isMutableADTType(adt: ADTType, mutableClasses: Set[Identifier], visited: Set[Identifier]): Boolean = {
    !visited(adt.id) &&
    adt.getSort.constructors.exists { cons =>
      cons.fields.exists { vd =>
        vd.flags.contains(IsVar) || isMutableType(vd.getType, mutableClasses, visited + adt.id)
      }
    }
  }
}

