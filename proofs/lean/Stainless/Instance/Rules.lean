/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Syntax

/-!
# The same up to type instantiation: related type environments

Where two type environments bind the same type parameters, to types that are the same up to type
instantiation (`TER`), a type or an expression is the same in both as itself, with every
variable in scope (`tr_refl`, `er_refl`).
-/

set_option linter.unusedVariables false

namespace Stainless.Instance
open Stainless.Semantics

/-- The type environments bind the same type parameters, to types that are the same up to type
instantiation. -/
def TER (tys₁ tys₂ : List TypeBinding) : Prop :=
  ∀ x, match lookup_type tys₁ x, lookup_type tys₂ x with
    | none, none => True
    | some (.TypeBinding _ u uenv), some (.TypeBinding _ w wenv) => TR Scope.all uenv u wenv w
    | _, _ => False

theorem ter_param {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) (x : Id) {S : Scope} :
    TR S tys₁ (.TypeParameter x) tys₂ (.TypeParameter x) := by
  have h := ht x
  split at h
  · exact .free (by assumption) (by assumption)
  · exact .param (by assumption) (by assumption) h
  · exact h.elim

mutual
theorem tr_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : Ty) {S : Scope}, (∀ x, S x) → TR S tys₁ a tys₂ a
  | .TypeParameter x, _, _ => ter_param ht x
  | .IntegerType, _, _ => .integerType_
  | .BooleanType, _, _ => .booleanType_
  | .UnitType, _, _ => .unitType_
  | .CharType, _, _ => .charType_
  | .RealType, _, _ => .realType_
  | .StringType, _, _ => .stringType_
  | (.BVType _ _), _, _ => .bVType_
  | (.FPType _ _), _, _ => .fPType_
  | .RoundingModeType, _, _ => .roundingModeType_
  | (.TupleType elems), _, hS => .tupleType_ (trs_refl ht elems hS)
  | (.SetType elem), _, hS => .setType_ (tr_refl ht elem hS)
  | (.BagType elem), _, hS => .bagType_ (tr_refl ht elem hS)
  | (.MapType from_ to), _, hS => .mapType_ (tr_refl ht from_ hS) (tr_refl ht to hS)
  | (.FunctionType from_ to), _, hS => .functionType_ (trs_refl ht from_ hS) (tr_refl ht to hS)
  | (.ADTType sort args), _, _ => .aDTType_ (trs_refl ht args (fun _ => trivial))
  | (.RefinementType id base prop), _, hS => .refinementType_ (tr_refl ht base hS) (er_refl ht prop (fun x => Or.inr (hS x)))
  | .PropType, _, _ => .propType_
  | (.PiType params to), _, hS => .piType_ (prs_refl ht params hS) (tr_refl ht to (fun x => Or.inr (hS x)))
  | (.SigmaType params to), _, hS => .sigmaType_ (prs_refl ht params hS) (tr_refl ht to (fun x => Or.inr (hS x)))
  | (.ArrayType base), _, hS => .arrayType_ (tr_refl ht base hS)
theorem trs_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List Ty) {S : Scope}, (∀ x, S x) → TRs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | t :: ts, _, hS => .cons (tr_refl ht t hS) (trs_refl ht ts hS)
theorem prs_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List Param) {S : Scope}, (∀ x, S x) → PRs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | .Param _ t :: ps, _, hS => .cons (tr_refl ht t hS) (prs_refl ht ps (fun x => Or.inr (hS x)))
theorem er_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : Expr) {S : Scope}, (∀ x, S x) → ER S tys₁ a tys₂ a
  | .Variable x, _, hS => .variable_ (hS x)
  | (.Assume pred body), _, hS => .assume_ (er_refl ht pred hS) (er_refl ht body hS)
  | (.Let id value body), _, hS => .let_ (er_refl ht value hS) (er_refl ht body (fun x => Or.inr (hS x)))
  | (.Application callee args), _, hS => .application_ (er_refl ht callee hS) (ers_refl ht args hS)
  | (.Lambda params body), _, hS => .lambda_ (prs_refl ht params hS) (er_refl ht body (fun x => Or.inr (hS x)))
  | (.Forall params body), _, hS => .forall_ (prs_refl ht params hS) (er_refl ht body (fun x => Or.inr (hS x)))
  | (.UninterpretedCall id tps args), _, hS => .uninterpretedCall_ (trs_refl ht tps (fun _ => trivial)) (ers_refl ht args hS)
  | .Error, _, _ => .error_
  | (.FunctionInvocation id tps args), _, hS => .functionInvocation_ (trs_refl ht tps (fun _ => trivial)) (ers_refl ht args hS)
  | (.IfExpr cond thenn elze), _, hS => .ifExpr_ (er_refl ht cond hS) (er_refl ht thenn hS) (er_refl ht elze hS)
  | (.CharLiteral _), _, _ => .charLiteral_
  | (.BVLiteral _ _ _), _, _ => .bVLiteral_
  | (.IntegerLiteral _), _, _ => .integerLiteral_
  | (.FractionLiteral _ _), _, _ => .fractionLiteral_
  | (.FPLiteral _ _ _), _, _ => .fPLiteral_
  | (.BooleanLiteral _), _, _ => .booleanLiteral_
  | (.StringLiteral _), _, _ => .stringLiteral_
  | .UnitLiteral, _, _ => .unitLiteral_
  | .RoundNearestTiesToEven, _, _ => .roundNearestTiesToEven_
  | .RoundNearestTiesToAway, _, _ => .roundNearestTiesToAway_
  | .RoundTowardPositive, _, _ => .roundTowardPositive_
  | .RoundTowardNegative, _, _ => .roundTowardNegative_
  | .RoundTowardZero, _, _ => .roundTowardZero_
  | (.ADT id tps args), _, hS => .aDT_ (trs_refl ht tps (fun _ => trivial)) (ers_refl ht args hS)
  | (.IsConstructor expr id), _, hS => .isConstructor_ (er_refl ht expr hS)
  | (.ADTSelector adt selector), _, hS => .aDTSelector_ (er_refl ht adt hS)
  | (.Equals lhs rhs), _, hS => .equals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.And exprs), _, hS => .and_ (ers_refl ht exprs hS)
  | (.Or exprs), _, hS => .or_ (ers_refl ht exprs hS)
  | (.Implies lhs rhs), _, hS => .implies_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.Not expr), _, hS => .not_ (er_refl ht expr hS)
  | (.StringConcat lhs rhs), _, hS => .stringConcat_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.SubString expr start end_), _, hS => .subString_ (er_refl ht expr hS) (er_refl ht start hS) (er_refl ht end_ hS)
  | (.StringLength expr), _, hS => .stringLength_ (er_refl ht expr hS)
  | (.Plus lhs rhs), _, hS => .plus_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.Minus lhs rhs), _, hS => .minus_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.UMinus expr), _, hS => .uMinus_ (er_refl ht expr hS)
  | (.Times lhs rhs), _, hS => .times_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.Division lhs rhs), _, hS => .division_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.Remainder lhs rhs), _, hS => .remainder_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.Modulo lhs rhs), _, hS => .modulo_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.LessThan lhs rhs), _, hS => .lessThan_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.GreaterThan lhs rhs), _, hS => .greaterThan_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.LessEquals lhs rhs), _, hS => .lessEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.GreaterEquals lhs rhs), _, hS => .greaterEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVNot expr), _, hS => .bVNot_ (er_refl ht expr hS)
  | (.BVAnd lhs rhs), _, hS => .bVAnd_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVOr lhs rhs), _, hS => .bVOr_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVXor lhs rhs), _, hS => .bVXor_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVShiftLeft lhs rhs), _, hS => .bVShiftLeft_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVAShiftRight lhs rhs), _, hS => .bVAShiftRight_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVLShiftRight lhs rhs), _, hS => .bVLShiftRight_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BVNarrowingCast expr width), _, hS => .bVNarrowingCast_ (er_refl ht expr hS)
  | (.BVWideningCast expr width), _, hS => .bVWideningCast_ (er_refl ht expr hS)
  | (.BVUnsignedToSigned expr), _, hS => .bVUnsignedToSigned_ (er_refl ht expr hS)
  | (.BVSignedToUnsigned expr), _, hS => .bVSignedToUnsigned_ (er_refl ht expr hS)
  | (.BVToInt expr), _, hS => .bVToInt_ (er_refl ht expr hS)
  | (.IntToBV width signed expr), _, hS => .intToBV_ (er_refl ht expr hS)
  | (.FPEquals lhs rhs), _, hS => .fPEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPAdd rm lhs rhs), _, hS => .fPAdd_ (er_refl ht rm hS) (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPSub rm lhs rhs), _, hS => .fPSub_ (er_refl ht rm hS) (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPUMinus expr), _, hS => .fPUMinus_ (er_refl ht expr hS)
  | (.FPFMA rm e1 e2 e3), _, hS => .fPFMA_ (er_refl ht rm hS) (er_refl ht e1 hS) (er_refl ht e2 hS) (er_refl ht e3 hS)
  | (.FPMul rm lhs rhs), _, hS => .fPMul_ (er_refl ht rm hS) (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPDiv rm lhs rhs), _, hS => .fPDiv_ (er_refl ht rm hS) (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPAbs expr), _, hS => .fPAbs_ (er_refl ht expr hS)
  | (.FPMax lhs rhs), _, hS => .fPMax_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPMin lhs rhs), _, hS => .fPMin_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPRound rm expr), _, hS => .fPRound_ (er_refl ht rm hS) (er_refl ht expr hS)
  | (.Sqrt rm expr), _, hS => .sqrt_ (er_refl ht rm hS) (er_refl ht expr hS)
  | (.FPCast exponent significand rm expr), _, hS => .fPCast_ (er_refl ht rm hS) (er_refl ht expr hS)
  | (.FPFromBinary exponent significand expr), _, hS => .fPFromBinary_ (er_refl ht expr hS)
  | (.FPToBV width signed rm expr), _, hS => .fPToBV_ (er_refl ht rm hS) (er_refl ht expr hS)
  | (.FPToReal expr), _, hS => .fPToReal_ (er_refl ht expr hS)
  | (.FPLessThan lhs rhs), _, hS => .fPLessThan_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPGreaterThan lhs rhs), _, hS => .fPGreaterThan_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPLessEquals lhs rhs), _, hS => .fPLessEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPGreaterEquals lhs rhs), _, hS => .fPGreaterEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FPIsZero expr), _, hS => .fPIsZero_ (er_refl ht expr hS)
  | (.FPIsInfinite expr), _, hS => .fPIsInfinite_ (er_refl ht expr hS)
  | (.FPIsNaN expr), _, hS => .fPIsNaN_ (er_refl ht expr hS)
  | (.FPIsNegative expr), _, hS => .fPIsNegative_ (er_refl ht expr hS)
  | (.FPIsPositive expr), _, hS => .fPIsPositive_ (er_refl ht expr hS)
  | (.FPIsNormal expr), _, hS => .fPIsNormal_ (er_refl ht expr hS)
  | (.FPIsSubnormal expr), _, hS => .fPIsSubnormal_ (er_refl ht expr hS)
  | (.Tuple exprs), _, hS => .tuple_ (ers_refl ht exprs hS)
  | (.TupleSelect tuple index), _, hS => .tupleSelect_ (er_refl ht tuple hS)
  | (.FiniteSet elems base), _, hS => .finiteSet_ (ers_refl ht elems hS) (tr_refl ht base hS)
  | (.SetAdd set elem), _, hS => .setAdd_ (er_refl ht set hS) (er_refl ht elem hS)
  | (.ElementOfSet elem set), _, hS => .elementOfSet_ (er_refl ht elem hS) (er_refl ht set hS)
  | (.SubsetOf lhs rhs), _, hS => .subsetOf_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.SetIntersection lhs rhs), _, hS => .setIntersection_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.SetUnion lhs rhs), _, hS => .setUnion_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.SetDifference lhs rhs), _, hS => .setDifference_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FiniteBag elems base), _, hS => .finiteBag_ (eps_refl ht elems hS) (tr_refl ht base hS)
  | (.BagAdd bag elem), _, hS => .bagAdd_ (er_refl ht bag hS) (er_refl ht elem hS)
  | (.MultiplicityInBag elem bag), _, hS => .multiplicityInBag_ (er_refl ht elem hS) (er_refl ht bag hS)
  | (.BagIntersection lhs rhs), _, hS => .bagIntersection_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BagUnion lhs rhs), _, hS => .bagUnion_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.BagDifference lhs rhs), _, hS => .bagDifference_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FiniteMap pairs default keys values), _, hS => .finiteMap_ (eps_refl ht pairs hS) (er_refl ht default hS) (tr_refl ht keys hS) (tr_refl ht values hS)
  | (.MapApply map key), _, hS => .mapApply_ (er_refl ht map hS) (er_refl ht key hS)
  | (.MapUpdated map key value), _, hS => .mapUpdated_ (er_refl ht map hS) (er_refl ht key hS) (er_refl ht value hS)
  | (.MapMerge mask map1 map2), _, hS => .mapMerge_ (er_refl ht mask hS) (er_refl ht map1 hS) (er_refl ht map2 hS)
  | (.PropAnd exprs), _, hS => .propAnd_ (ers_refl ht exprs hS)
  | (.PropOr exprs), _, hS => .propOr_ (ers_refl ht exprs hS)
  | (.PropImplies lhs rhs), _, hS => .propImplies_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.PropNot expr), _, hS => .propNot_ (er_refl ht expr hS)
  | (.PropEquals lhs rhs), _, hS => .propEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.PropIf cond thenn elze), _, hS => .propIf_ (er_refl ht cond hS) (er_refl ht thenn hS) (er_refl ht elze hS)
  | (.PropAssume pred body), _, hS => .propAssume_ (er_refl ht pred hS) (er_refl ht body hS)
  | (.ExtEquals lhs rhs), _, hS => .extEquals_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.ExtElementOfSet elem set), _, hS => .extElementOfSet_ (er_refl ht elem hS) (er_refl ht set hS)
  | (.ExtSubsetOf lhs rhs), _, hS => .extSubsetOf_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | .NoTree, _, _ => .noTree_
  | (.Choose res tps args tpe pred), _, hS => .choose_ (trs_refl ht tps (fun _ => trivial)) (ers_refl ht args hS) (tr_refl ht tpe hS) (er_refl ht pred (fun x => Or.inr (hS x)))
  | (.Require pred body), _, hS => .require_ (er_refl ht pred hS) (er_refl ht body hS)
  | (.Annotated body), _, hS => .annotated_ (er_refl ht body hS)
  | (.Ensuring body res post), _, hS => .ensuring_ (er_refl ht body hS) (er_refl ht post (fun x => Or.inr (hS x)))
  | (.Assert pred body), _, hS => .assert_ (er_refl ht pred hS) (er_refl ht body hS)
  | (.MatchExpr scrutinee cases), _, hS => .matchExpr_ (er_refl ht scrutinee hS) (mcs_refl ht cases hS)
  | (.Passes in_ out cases), _, hS => .passes_ (er_refl ht in_ hS) (er_refl ht out hS) (mcs_refl ht cases hS)
  | (.JVMDivision lhs rhs), _, hS => .jVMDivision_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.JVMRemainder lhs rhs), _, hS => .jVMRemainder_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.JVMShiftLeft lhs rhs), _, hS => .jVMShiftLeft_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.JVMAShiftRight lhs rhs), _, hS => .jVMAShiftRight_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.JVMLShiftRight lhs rhs), _, hS => .jVMLShiftRight_ (er_refl ht lhs hS) (er_refl ht rhs hS)
  | (.FiniteArray elems), _, hS => .finiteArray_ (ers_refl ht elems hS)
  | (.LargeArray elems default size), _, hS => .largeArray_ (aes_refl ht elems hS) (er_refl ht default hS) (er_refl ht size hS)
  | (.ArraySelect array index), _, hS => .arraySelect_ (er_refl ht array hS) (er_refl ht index hS)
  | (.ArrayUpdated array index value), _, hS => .arrayUpdated_ (er_refl ht array hS) (er_refl ht index hS) (er_refl ht value hS)
  | (.ArrayLength array), _, hS => .arrayLength_ (er_refl ht array hS)
  | (.Decreases body), _, hS => .decreases_ (er_refl ht body hS)
  | (.Max exprs), _, hS => .max_ (ers_refl ht exprs hS)
  | (.SizedADT id tps args size), _, hS => .sizedADT_ (trs_refl ht tps (fun _ => trivial)) (ers_refl ht args hS) (er_refl ht size hS)
theorem ers_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List Expr) {S : Scope}, (∀ x, S x) → ERs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | e :: es, _, hS => .cons (er_refl ht e hS) (ers_refl ht es hS)
theorem oe_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : Option Expr) {S : Scope}, (∀ x, S x) → OE S tys₁ a tys₂ a
  | none, _, _ => .none
  | some e, _, hS => .some (er_refl ht e hS)
theorem eps_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List ExprPair) {S : Scope}, (∀ x, S x) → EPs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | .ExprPair a b :: es, _, hS => .cons (er_refl ht a hS) (er_refl ht b hS) (eps_refl ht es hS)
theorem aes_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List ArrayEntry) {S : Scope}, (∀ x, S x) → AEs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | .ArrayEntry _ a :: es, _, hS => .cons (er_refl ht a hS) (aes_refl ht es hS)
theorem mcs_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List MatchCase) {S : Scope}, (∀ x, S x) → MCs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | .MatchCase p g a :: cs, _, hS => .cons (pt_refl ht p hS) (oe_refl ht g (fun x => Or.inr (hS x)))
      (er_refl ht a (fun x => Or.inr (hS x))) (mcs_refl ht cs hS)
theorem pt_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : Pattern) {S : Scope}, (∀ x, S x) → PT S tys₁ a tys₂ a
  | (.WildcardPattern _), _, _ => .wildcardPattern_
  | (.ADTPattern binder id subs), _, hS => .aDTPattern_ (pts_refl ht subs hS)
  | (.TuplePattern binder subs), _, hS => .tuplePattern_ (pts_refl ht subs hS)
  | (.LiteralPattern binder lit), _, hS => .literalPattern_ (er_refl ht lit hS)
  | (.AlternativePattern binder subs), _, hS => .alternativePattern_ (pts_refl ht subs hS)
  | (.RefinementPattern underlying param pred), _, hS => .refinementPattern_ (pt_refl ht underlying hS) (er_refl ht pred (fun x => Or.inr (hS x)))
  | (.UnapplyPattern binder recs id tps is_empty is_empty_tps get get_tps subs), _, hS => .unapplyPattern_ (ers_refl ht recs hS) (trs_refl ht tps (fun _ => trivial)) (trs_refl ht is_empty_tps (fun _ => trivial)) (trs_refl ht get_tps (fun _ => trivial)) (pts_refl ht subs hS)
theorem pts_refl {tys₁ tys₂ : List TypeBinding} (ht : TER tys₁ tys₂) :
    ∀ (a : List Pattern) {S : Scope}, (∀ x, S x) → PTs S tys₁ a tys₂ a
  | [], _, _ => .nil
  | p :: ps, _, hS => .cons (pt_refl ht p hS) (pts_refl ht ps hS)
end

end Stainless.Instance
