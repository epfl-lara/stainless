# Partial evaluation can erase safety checks and crash on valid programs

Codex checked Stainless `main` at `d6f0fa78` using native Z3 with the verification cache disabled. Partial evaluation can make unsafe programs verify and can abort verification on valid programs.

## Safety checks disappear

```scala
import stainless.lang.*

object Repro {
  def discardedAssertion: BigInt = partialEval {
    val unused = { assert(false); BigInt(1) }
    BigInt(42)
  }.ensuring(_ == 42)

  def division(d: BigInt): Boolean = partialEval {
    BigInt(1) / d == BigInt(1) / d
  }.ensuring(res => res)
}
```

**Actual behavior.** Stainless simplifies the first body to `42` and the second to `true`, then verifies both postconditions. Removing the wrappers exposes the failing assertion and the division-by-zero counterexample at `d = 0`.

**Expected behavior.** Partial evaluation should preserve the safety obligations of the original expression. The strict `val` evaluates its initializer, and the equality evaluates both operands.

`PartialEvaluation` uses `PurityOptions.assumeChecked` before VC generation. This lets the simplifier discard the unused binding with its assertion. The Boolean simplifier can also fold the equality before `AssertionInjector` inserts the division checks. A change to dead-binding elimination alone would leave the second case open.

## Other partial-evaluation failures

| Reproducer | Actual behavior | Expected behavior |
| --- | --- | --- |
| `manual/PartialEvalSpecBinding.scala` | Inlining leaves a free `k`. Verification aborts with `Variable k is not defined in context`. | Keep the binding of `k` in scope for both the precondition and the inlined body. |
| `manual/PartialEvalRecursiveGuard.scala` | The productivity check re-enters itself while simplifying a recursive guard and throws `StackOverflowError`. The check runs before the callee is blocked or unfolding fuel is consumed. | Residualize the call when the guard cannot be simplified within the unfolding bound. |
| `PartialEvalOpaque.scala` | Adding `@partialEval` to an `@opaque` function exposes its body and proves a caller postcondition that fails with `@opaque` alone. | Define how the annotations interact. The documented behavior of `@opaque` is to hide the body during verification of calls. |

<details>
<summary>Standalone Scala inputs for the additional cases</summary>

Save and run each block as a separate file. Each crash reproducer verifies after removing `@pe`. The opaque caller then fails its postcondition.

```scala
import stainless.lang.*
import stainless.annotation.{partialEval => pe}

object PartialEvalSpecBinding {
  @pe
  def inc(n: BigInt): BigInt = {
    val k = n + 1
    require(k > 0)
    k
  }

  def caller: BigInt = inc(BigInt(5)).ensuring(_ == 6)
}
```

```scala
import stainless.lang.*
import stainless.annotation.{partialEval => pe}

object PartialEvalRecursiveGuard {
  @pe
  def f(n: BigInt): Boolean = {
    require(n >= 0)
    decreases(n)
    if (n == 0) true else if (f(n - 1)) f(n - 1) else false
  }

  def caller(n: BigInt): Boolean = {
    require(n >= 0)
    f(n)
  }
}
```

```scala
import stainless.lang.*
import stainless.annotation.{opaque, partialEval => pe}

object PartialEvalOpaque {
  @opaque @pe
  def hidden(n: BigInt): BigInt = n + 1

  def caller(n: BigInt): BigInt = hidden(n).ensuring(_ == n + 1)
}
```

</details>

## Run the benchmarks

Run each file individually from the repository root. `--debug=partial-eval` shows the call and its residual expression.

```bash
bench=frontends/benchmarks/verification/false-valid
for file in PartialEvalDiscardedAssertion.scala PartialEvalDivisionByZero.scala \
  PartialEvalOpaque.scala manual/PartialEvalSpecBinding.scala \
  manual/PartialEvalRecursiveGuard.scala; do
  ./stainless-dotty --solvers=nativez3 --vc-cache=false --debug=partial-eval "$bench/$file"
done
```

The hard-coded solver timeout discussed in #719 can change how much simplification takes place. Replacing that timeout with a deterministic bound would leave the safety and scoping bugs above in place.
