package stainless
package genc
package phases

import ir.IRs.{ SIR, TIR }
import ir.TailRecSimpTransformer
import ir.TailRecTransformer

// Lean validates SIR before simplification against the final TIR in
// proofs/genc/GenC/TailRec/Project.lean (checkChanges_sound).
// See proofs/genc/TAILREC.md when changing this pass.
class TailRecElimPhase(using override val context: inox.Context) extends LeonPipeline[SIR.Prog, TIR.Prog](context) {
  val name = "TailRecElim"

  private given givenDebugSection: DebugSectionGenC.type = DebugSectionGenC

  def run(sprog: SIR.Prog): TIR.Prog =
    val simplTransformer = new TailRecSimpTransformer
    val sprog1 = simplTransformer(sprog)
    new TailRecTransformer(context)(sprog1)
}

