import stainless.lang.*
import stainless.annotation.*

object GencVisibleFieldAccess:
  final case class Counter(@ignore @gencVisible var ticks: Int, @ghost var count: BigInt):
    // Verification does not see `ticks`: only the @gencVisible functions can use it
    def read: Int = ticks
