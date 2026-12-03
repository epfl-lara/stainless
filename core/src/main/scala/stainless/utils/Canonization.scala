/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package utils

import inox.collections.*

import scala.collection.mutable

class Canonization(val trees: stainless.ast.Trees) { self =>
  val s: self.trees.type = self.trees
  val t: self.trees.type = self.trees

  import self.trees._

  protected class IdTransformer(override val s: self.trees.type,
                                override val t: self.trees.type,
                                val symbols: trees.Symbols) extends transformers.ConcreteTreeTransformer(s, t) {

    def this(symbols: trees.Symbols) = this(self.trees, self.trees, symbols)

    // Stores the transformed function and ADT definitions
    protected var transformedFunctions = new mutable.ListBuffer[FunDef]()
    protected var transformedSorts = new mutable.ListBuffer[ADTSort]()

    private var localCounter = 0
    // Maps an original identifier to a normalized identifier
    protected final val ids: mutable.Map[Identifier, Identifier] = MutableOrderedMap.empty

    protected final def freshId(): Identifier = {
      localCounter = localCounter + 1
      FreshIdentifier.canonical(localCounter)
    }

    override def transform(id: Identifier): Identifier = {
      val visited = ids contains id
      val nid = ids.getOrElse(id, {
        val res = freshId()
        ids(id) = res
        res
      })

      if ((symbols.functions contains id) && !visited) {
        transformedFunctions += transform(symbols.getFunction(id))
      } else if ((symbols.sorts contains id) && !visited) {
        transformedSorts += transform(symbols.getSort(id))
      }

      nid
    }

    final def functions: Seq[FunDef] = transformedFunctions.toSeq
    final def sorts: Seq[ADTSort] = transformedSorts.toSeq
  }

  def apply(syms: Symbols, expr: Expr): (Symbols, Expr) = {
    val transformer = new IdTransformer(syms)
    val newExpr = transformer.transform(expr)
    val newSyms = NoSymbols.withFunctions(transformer.functions).withSorts(transformer.sorts)
    (newSyms, newExpr)
  }
}

class XlangCanonization(override val trees: extraction.xlang.Trees) extends Canonization(trees) { self =>
  import trees._

  protected class XlangIdTransformer(override val s: self.trees.type,
                                     override val t: self.trees.type,
                                     override val symbols: trees.Symbols)
    extends IdTransformer(s, t, symbols)
       with extraction.oo.TreeTransformer {

    def this(symbols: trees.Symbols) = this(self.trees, self.trees, symbols)

    protected var transformedClasses = new mutable.ListBuffer[ClassDef]()
    protected var transformedTypeDefs = new mutable.ListBuffer[TypeDef]()

    override def transform(id: Identifier): Identifier = {
      val visited = ids contains id
      val nid = ids.getOrElseUpdate(id, freshId())

      if ((symbols.functions contains id) && !visited) {
        transformedFunctions += transform(symbols.getFunction(id))
      } else if ((symbols.sorts contains id) && !visited) {
        transformedSorts += transform(symbols.getSort(id))
      } else if ((symbols.classes contains id) && !visited) {
        transformedClasses += transform(symbols.getClass(id))
      } else if ((symbols.typeDefs contains id) && !visited) {
        transformedTypeDefs += transform(symbols.getTypeDef(id))
      }

      nid
    }

    final def classes: Seq[ClassDef] = transformedClasses.toSeq
    final def typeDefs: Seq[TypeDef] = transformedTypeDefs.toSeq
  }

  def apply(syms: Symbols, ids: Seq[Identifier]): (Symbols, Seq[Identifier]) = {
    val transformer = new XlangIdTransformer(syms)
    val newIdentifiers = ids.map(transformer.transform)
    val newSyms = NoSymbols
      .withFunctions(transformer.functions)
      .withSorts(transformer.sorts)
      .withClasses(transformer.classes)
      .withTypeDefs(transformer.typeDefs)

    (newSyms, newIdentifiers)
  }
}

object Canonization {
  def apply(p: inox.Program { val trees: ast.Trees }): Canonization { val trees: p.trees.type } = {
    class Impl(override val trees: p.trees.type) extends Canonization(trees)
    new Impl(p.trees)
  }
}

object XlangCanonization {
  def apply(tr: extraction.xlang.Trees): XlangCanonization { val trees: tr.type } = {
    class Impl(override val trees: tr.type) extends XlangCanonization(trees)
    new Impl(tr)
  }
}
