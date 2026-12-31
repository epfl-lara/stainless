/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package methods

import inox.collections.*


import inox.utils.Graphs._

trait CallGraph extends ast.CallGraph {
  protected val trees: methods.Trees
  import trees._

  /** Registers the methods invoked, as calls. */
  protected trait MethodCallCollector extends OOSelfTreeTraverser with StainlessFunctionCollector {
    override def traverse(e: Expr): Unit = e match {
      case MethodInvocation(_, id, _, _) =>
        register(id)
        super.traverse(e)
      case _ =>
        super.traverse(e)
    }
  }

  protected class MethodsFunctionCollector extends ConcreteStainlessFunctionCollector with MethodCallCollector

  override protected def getFunctionCollector = new MethodsFunctionCollector
}

trait DependencyGraph extends oo.DependencyGraph with CallGraph {
  import trees._
  import symbols.given

  /** Registers the class a method belongs to, and the classes of `this` and `super`. */
  protected trait MethodClassCollector extends OOSelfTreeTraverser with Collector {
    override def traverse(flag: Flag): Unit = flag match {
      case IsMethodOf(id) =>
        register(id)
        super.traverse(flag)
      case _ =>
        super.traverse(flag)
    }

    override def traverse(expr: Expr): Unit = expr match {
      case This(ct) =>
        register(ct.id)
        super.traverse(expr)
      case Super(ct) =>
        register(ct.id)
        super.traverse(expr)
      case _ =>
        super.traverse(expr)
    }
  }

  protected class MethodsClassCollector extends ClassCollector(trees) with MethodClassCollector

  override protected def getClassCollector: ClassCollector = new MethodsClassCollector

  protected class MethodsDependencyCollector extends ClassCollector(trees) with MethodClassCollector
    with StainlessDependencyCollector with MethodCallCollector

  override protected def getDependencyCollector: Option[Collector] = Some(new MethodsDependencyCollector)

  // Add an edge between a node `n` and an override `oid` of a function `fd` if
  // `n` has transitive edges to `fd` and transitive edges to `cid`, the class of `oid`
  protected def addEdgesToOverrides(g: DiGraph[Identifier, SimpleEdge[Identifier]]) = {
    var res = g
    for (fd <- symbols.functions.values) {
      for (oid <- overrides(fd)) {
        symbols.getFunction(oid).flags.collectFirst {
          case IsMethodOf(cid) =>
            // we look at transitive edges in `res` rather than in `g` in 
            // order to take into account newly added edges
            for (n <- (res.transitivePred(fd.id) + fd.id) & (res.transitivePred(cid) + cid)) {
              res += SimpleEdge(n, oid)
            }
        }
      }
    }
    res
  }

  private def laws(cd: ClassDef): Set[Identifier] = {
    (cd +: cd.ancestors.map(_.cd)).reverse.foldLeft(OrderedMap[Symbol, Identifier]()) {
      case (laws, cd) =>
        val methods = cd.methods
        val newLaws = methods
          .filter(id => symbols.getFunction(id).flags.exists(_.name == "law"))
          .map(id => id.symbol -> id)
        laws -- methods.map(_.symbol) ++ newLaws
    }.values.toOrderedSet
  }

  private def overrides(fd: FunDef): Set[Identifier] = {
    if (!fd.id.isInstanceOf[SymbolIdentifier]) return OrderedSet.empty

    val symbol = fd.id.asInstanceOf[SymbolIdentifier].symbol

    (fd.flags.collectFirst { case IsMethodOf(cid) => cid }) match {
      case None => OrderedSet.empty
      case Some(cid) =>
        def rec(cd: ClassDef): Set[Identifier] = cd.children(using symbols).flatMap {
          cd => cd.methods.find(_.symbol == symbol) match {
            case Some(id) => OrderedSet(id: Identifier)
            case None => rec(cd)
          }
        }.toOrderedSet

        rec(symbols.getClass(cid))
    }
  }

  override protected def computeDependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = {
    var g = super.computeDependencyGraph

    for (cd <- symbols.classes.values) {
      cd.invariant foreach { inv => g += SimpleEdge(cd.id, inv.id) }
      symbols.paramInits(cd.id) foreach { paramInit => g += SimpleEdge(cd.id, paramInit.id) }

      if (!(cd.flags contains IsAbstract)) {
        laws(cd) foreach { law => g += SimpleEdge(law, cd.id) }
      }

      // A class depends on the methods of the ghost traits that it extends, which [[GhostTraits]] copies into the class
      for (ct <- cd.parents; pcd <- symbols.lookupClass(ct.id) if GhostTraits.isGhostTrait(pcd.flags.map(_.name))) {
        pcd.methods foreach { law => g += SimpleEdge(cd.id, law) }
      }

      for (fid <- cd.methods if symbols.getFunction(fid).isAccessor) {
        g += SimpleEdge(cd.id, fid)
      }

      // A class depends on the `equals` that it overrides: `==` on its values calls it (see [[UserEquality]])
      if (cd.flags contains OverridesEquals) {
        for (fid <- cd.methods; fd = symbols.getFunction(fid)
             if fd.id.name == "equals" && fd.tparams.isEmpty && fd.params.map(_.getType) == Seq(AnyType())) {
          g += SimpleEdge(cd.id, fid)
        }
      }
      // The proofs of the laws of a quotient (see [[innerfuns.QuotientEncoding]])
      if ((cd +: cd.ancestors(using symbols).map(_.cd)).exists(_.flags.exists { case QuotientClass(_) => true case _ => false })) {
        for (fid <- cd.methods if innerfuns.QuotientEncoding.isLawName(fid.name)) {
          g += SimpleEdge(cd.id, fid)
        }
      }
      if (cd.flags.exists { case QuotientClass(_) => true case _ => false }) {
        for (fd <- symbols.functions.values if innerfuns.QuotientEncoding.isLawName(fd.id.name) && !fd.isMethod) {
          (cd.id, fd.id) match {
            case (cid: SymbolIdentifier, fid: SymbolIdentifier) if fid.symbol.path.init == cid.symbol.path =>
              g += SimpleEdge(cd.id, fd.id)
            case _ =>
          }
        }
      }
    }

    for (fd <- symbols.functions.values; id <- overrides(fd)) {
      g += SimpleEdge(id, fd.id)
    }

    inox.utils.fixpoint(addEdgesToOverrides)(g)
  }
}
