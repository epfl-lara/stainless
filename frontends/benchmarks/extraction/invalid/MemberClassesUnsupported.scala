object MemberClassesUnsupported {

  trait WithCaseObject {
    case object Inner {
      case class InMemberCaseObject()
    }
  }

  case object Obj {
    case class InCaseObject()
  }

  // Case classes compare structurally, while outer instances are compared by reference
  case class CaseOuter() {
    case class CaseInner()
    object CaseInnerObject
  }

  def local: BigInt = {
    case class Local() {
      case class InLocal()
    }
    0
  }

}
