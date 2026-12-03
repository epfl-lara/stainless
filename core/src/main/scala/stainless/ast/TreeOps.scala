/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package ast

trait TreeOps extends inox.ast.TreeOps { self: Trees =>

  trait StainlessSelfTreeTransformer extends transformers.TreeTransformer with SelfTreeTransformer

  trait StainlessSelfTreeTraverser extends transformers.TreeTraverser with SelfTreeTraverser

  // Implementation of these traits as classes, as a conveniance when we want to create an anonymous transformer/traverser.

  class ConcreteStainlessSelfTreeTransformer(override val s: self.type, override val t: self.type) extends StainlessSelfTreeTransformer {
    def this() = this(self, self)
  }

  class ConcreteStainlessSelfTreeTraverser(override val trees: self.type) extends StainlessSelfTreeTraverser {
    def this() = this(self)
  }

}

