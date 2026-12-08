import stainless.lang.*
import stainless.annotation.*

object IgnoredFieldAccess:
  final case class Counter(@ignore var ticks: Int, @ghost var count: BigInt):
    // Verification does not see `ticks`: only the @ignore functions and the bodies of the @extern ones can use it
    def read: Int = ticks
