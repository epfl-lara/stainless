/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Syntax
import Stainless.Equivalent

/-!
# The same up to type instantiation: values

Two values are the same up to type instantiation (`EVT`) when they are the same apart from the
closures and the propositions in them, whose lambdas and terms are the same up to type
instantiation in their type environments, and whose environments give such values to the
variables in scope. The type that a set, a bag or a map carries is the resolved one of its
elements, which nothing reads, so the relation leaves it free.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

mutual
inductive EVT : Value → Value → Prop
  | scalar {v} : scalar v = true → EVT v v
  | tuple {vs ws} : EVTs vs ws → EVT (.TupleV vs) (.TupleV ws)
  | closure {xs ps qs b c tys₁ tys₂ vars₁ vars₂} : PRs xs tys₁ ps tys₂ qs →
      ER (param_ids ps ++ xs) tys₁ b tys₂ c → VRT xs vars₁ vars₂ →
      EVT (.ClosureV ps b (.Env tys₁ vars₁)) (.ClosureV qs c (.Env tys₂ vars₂))
  | prop {xs t u tys₁ tys₂ vars₁ vars₂} : ER xs tys₁ t tys₂ u → VRT xs vars₁ vars₂ →
      EVT (.PropV t (.Env tys₁ vars₁)) (.PropV u (.Env tys₂ vars₂))
  | set {t u xs ys} : EVTs xs ys → EVT (.SetV t xs) (.SetV u ys)
  | bag {t u xs ys} : EBT xs ys → EVT (.BagV t xs) (.BagV u ys)
  | map {k l t u xs ys d e} : EMT xs ys → EVT d e → EVT (.MapV k t xs d) (.MapV l u ys e)
  | adt {c tps vs ws} : EVTs vs ws → EVT (.ADTV c tps vs) (.ADTV c tps ws)
  | array {vs ws} : EVTs vs ws → EVT (.ArrayV vs) (.ArrayV ws)

inductive EVTs : List Value → List Value → Prop
  | nil : EVTs [] []
  | cons {v w vs ws} : EVT v w → EVTs vs ws → EVTs (v :: vs) (w :: ws)

inductive EBT : List BagEntry → List BagEntry → Prop
  | nil : EBT [] []
  | cons {v w n xs ys} : EVT v w → EBT xs ys → EBT (.BagEntry v n :: xs) (.BagEntry w n :: ys)

inductive EMT : List MapEntry → List MapEntry → Prop
  | nil : EMT [] []
  | cons {k l v w xs ys} : EVT k l → EVT v w → EMT xs ys →
      EMT (.MapEntry k v :: xs) (.MapEntry l w :: ys)

/-- The environments give values that are the same up to type instantiation to the variables of
the scope, or bind neither. -/
inductive VRT : List Id → List Binding → List Binding → Prop
  | nil {vars₁ vars₂} : VRT [] vars₁ vars₂
  | bound {x xs vars₁ vars₂ a b} : lookup_var vars₁ x = .Ok a → lookup_var vars₂ x = .Ok b →
      EVT a b → VRT xs vars₁ vars₂ → VRT (x :: xs) vars₁ vars₂
  | unbound {x xs vars₁ vars₂} : lookup_var vars₁ x = .Stuck → lookup_var vars₂ x = .Stuck →
      VRT xs vars₁ vars₂ → VRT (x :: xs) vars₁ vars₂
end

end Stainless.Instance
