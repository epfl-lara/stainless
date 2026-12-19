/- Copyright 2009-2026 EPFL, Lausanne -/
import Std
namespace XLang

inductive Field where
  | node (sort : String)
  | many (elem : Field)
  | opt (elem : Field)
  | pair (fst snd : Field)
  | id | bool | int32 | integer | char | quoted | bits
  deriving Repr

structure NodeSpec where
  sorts : List String
  fields : List Field
  position : Bool
  deriving Repr

end XLang
