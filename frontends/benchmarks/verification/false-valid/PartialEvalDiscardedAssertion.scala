import stainless.lang.*

object PartialEvalDiscardedAssertion {
  def f: BigInt = partialEval {
    // Evaluating this binding should fail even though its value is unused.
    // Partial evaluation removes the binding before verification checks the assertion.
    val unused = { assert(false); BigInt(1) }
    BigInt(42)
  }.ensuring(_ == 42)
}
