import stainless.lang.*
import stainless.annotation.{opaque, partialEval => pe}

object PartialEvalOpaque {
  @opaque @pe
  def hidden(n: BigInt): BigInt = n + 1

  // Partial evaluation exposes hidden's body and proves the caller's postcondition.
  // With @opaque alone, the caller cannot prove the postcondition.
  def caller(n: BigInt): BigInt = hidden(n).ensuring(_ == n + 1)
}
