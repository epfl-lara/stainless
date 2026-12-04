object NaansToGo {
  def same[T](x:T,y:T): Boolean = { x == y }
  
  def id[T](x: T) : T = x

  val naan : Double = Double.NaN
  val naanTakeaway : Any = naan
  
  def naanIsNotaNaan : Boolean = {
    same(naan, naan)
  }.ensuring(_ == false)

  def unlessInABox : Boolean = {
    same(naanTakeaway, naanTakeaway)
  }.ensuring(_ == true)
}
