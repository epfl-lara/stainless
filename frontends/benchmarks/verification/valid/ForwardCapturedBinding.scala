object ForwardCapturedBinding {
  // `read` takes `r` as a parameter, as the definition of `r` calls the local function `seed`, so
  // `relay`, which calls `read`, must take `r` too
  def f(): BigInt = {
    def seed(): BigInt = BigInt(1)
    val r = seed()
    def read(): BigInt = r
    def relay(): BigInt = read()
    relay()
  }.ensuring(_ == 1)
}
