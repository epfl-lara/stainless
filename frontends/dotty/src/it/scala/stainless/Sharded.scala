package stainless

import org.scalatest.{Args, Status, Suite, SucceededStatus}
import scala.util.hashing.MurmurHash3

/** Runs a share of the tests of a suite, to split the integration tests between CI jobs.
  *
  * With `-Dtest-shard=i/n`, a suite runs the tests whose key hashes to `i` (from 1 to `n`),
  * so the shards split every suite, new ones and new benchmarks included, without a list
  * to maintain. Without the property, a suite runs all its tests.
  *
  * The suites built on `ComponentTestSuite.testAll` or `ConfigurableTests` don't mix this trait
  * in: they register only the benchmarks of their shard, keyed by benchmark, with all its
  * configurations. `testAll` still loads every file, as benchmarks can use each other's
  * definitions.
  */
trait Sharded extends Suite {
  /** The key of a test, which the tests that depend on each other must share. */
  protected def shardKey(testName: String): String = testName

  // Filtering testNames has no effect: ScalaTest runs the tests it registered.
  abstract override protected def runTest(testName: String, args: Args): Status =
    if (Sharded.keeps(s"$suiteName :: ${shardKey(testName)}")) super.runTest(testName, args)
    else SucceededStatus
}

object Sharded {
  val shard: Option[(Int, Int)] = sys.props.get("test-shard").filter(_.nonEmpty).map { s =>
    s.split('/') match {
      case Array(i, n) if i.toIntOption.zip(n.toIntOption).exists((i, n) => 1 <= i && i <= n) => (i.toInt, n.toInt)
      case _ => throw new IllegalArgumentException(s"-Dtest-shard=$s: expected i/n, with 1 <= i <= n")
    }
  }

  /** Whether this shard runs the test or benchmark of the given key. */
  def keeps(key: String): Boolean =
    shard.forall((i, n) => Math.floorMod(MurmurHash3.stringHash(key), n) == i - 1)
}
