package stainless

import org.scalatest.Suite

/** Runs a share of the tests of a suite, to split the integration tests between CI jobs.
  *
  * With `-Dtest-shard=i/n`, a suite runs the tests whose names hash to `i` (from 1 to `n`),
  * so the shards split every suite, new ones and new benchmarks included, without a list
  * to maintain. Without the property, a suite runs all its tests.
  */
trait Sharded extends Suite {
  override def testNames: Set[String] =
    Sharded.shard.fold(super.testNames) { (i, n) =>
      super.testNames.filter(name => Math.floorMod(scala.util.hashing.MurmurHash3.stringHash(s"$suiteName :: $name"), n) == i - 1)
    }
}

object Sharded {
  val shard: Option[(Int, Int)] = sys.props.get("test-shard").filter(_.nonEmpty).map { s =>
    s.split('/') match {
      case Array(i, n) if i.toIntOption.zip(n.toIntOption).exists((i, n) => 1 <= i && i <= n) => (i.toInt, n.toInt)
      case _ => throw new IllegalArgumentException(s"-Dtest-shard=$s: expected i/n, with 1 <= i <= n")
    }
  }
}
