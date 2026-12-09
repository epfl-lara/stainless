/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package oo

import inox.utils.Graphs._

trait DependencyGraph extends ast.DependencyGraph { self =>
  protected val trees: oo.Trees
  import trees._

  // We first extend TreeTraverser and then Collector, otherwise we get the following error:
  //
  //   cannot override final member:
  //      final override def traverse(e: Expr, env: Env): Unit (defined in trait TreeTraverser)
  //      with  override def traverse(e: Expr, env: Env): Unit (defined in trait Traverser)
  //
  protected class ClassCollector(override val trees: self.trees.type)
    extends TreeTraverser with Collector {

    def this() = this(self.trees)

    def traverseDef(defn: Definition): Unit = defn match {
      case as: ADTSort => traverse(as)
      case fd: FunDef => traverse(fd)
      case cd: ClassDef => traverse(cd)
      case td: TypeDef => traverse(td)
    }

    override def traverse(tpe: Type): Unit = tpe match {
      case ClassType(id, _) =>
        register(id)
        super.traverse(tpe)
      case TypeSelect(_, id) =>
        register(id)
        super.traverse(tpe)
      case _ =>
        super.traverse(tpe)
    }

    override def traverse(pat: Pattern): Unit = pat match {
      case ClassPattern(_, ct, _) =>
        register(ct.id)
        super.traverse(pat)
      case _ =>
        super.traverse(pat)
    }

    override def traverse(expr: Expr): Unit = expr match {
      case ClassConstructor(ct, _) =>
        register(ct.id)
        super.traverse(expr)
      case _ =>
        super.traverse(expr)
    }
  }

  protected def getClassCollector: ClassCollector = new ClassCollector

  /** Collects the classes along with the calls and sorts, so that functions and sorts are walked once. */
  protected class OODependencyCollector extends ClassCollector(trees) with OOSelfTreeTraverser with StainlessDependencyCollector

  override protected def getDependencyCollector: Option[Collector] = Some(new OODependencyCollector)

  private def collectAll(defn: Definition): Set[Identifier] = {
    val collector = getClassCollector
    collector.traverseDef(defn)
    collector.result
  }

  override protected def computeDependencyGraph: DiGraph[Identifier, SimpleEdge[Identifier]] = {
    // The classes that functions and sorts use are collected with their other dependencies.
    var g = super.computeDependencyGraph

    for (cd <- symbols.classes.values; id <- collectAll(cd)) {
      g += SimpleEdge(cd.id, id)
    }

    for (td <- symbols.typeDefs.values; id <- collectAll(td)) {
      g += SimpleEdge(td.id, id)
    }

    // A class depends on its type members: their definitions are part of the class even when nothing mentions
    // them, as they define the abstract type members of its ancestors (`class B extends A { type M = Any }`)
    for (td <- symbols.typeDefs.values; case IsTypeMemberOf(cid) <- td.flags) {
      g += SimpleEdge(cid, td.id)
    }

    for (cd <- symbols.classes.values) {
      cd.flags
        .collectFirst { case HasADTInvariant(id) => id }
        .foreach { inv => g += SimpleEdge(cd.id, inv) }

      for (p <- cd.parents) {
        g += SimpleEdge(cd.id, p.id)
      }

      if (cd.flags.contains(IsSealed))
        cd.children(using symbols) foreach { dd =>
          g += SimpleEdge(cd.id, dd.id)
        }
    }

    g
  }

}
