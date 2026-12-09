/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# The same up to type instantiation: types and expressions

Two types, read in two type environments, are the same up to the instantiation of type
parameters (`TR`) when unfolding the type parameters that the environments bind makes them the
same. So are two expressions (`ER`) that differ only in such types. A type argument, and the type
that an environment binds a type parameter to, are read without variables, so they are related
with none in scope; elsewhere the relation is of the types and expressions whose free variables
are in the scope `xs`, which the binders extend.

The relations follow the datatypes of the semantics, one rule per constructor, apart from the
rules of type parameters (`TR.free`, `TR.unfoldL`, `TR.unfoldR`) and of variables.
-/

namespace Stainless.Instance
open Stainless.Semantics

/-- The variables that a pattern binds when it matches. -/
def obinder : Option Id → List Id
  | none => []
  | some x => [x]

mutual
def pbinders : Pattern → List Id
  | .WildcardPattern b => obinder b
  | .ADTPattern b _ subs => obinder b ++ pbinders_all subs
  | .TuplePattern b subs => obinder b ++ pbinders_all subs
  | .LiteralPattern b _ => obinder b
  | .AlternativePattern b _ => obinder b
  | .RefinementPattern under _ _ => pbinders under
  | .UnapplyPattern b _ _ _ _ _ _ _ subs => obinder b ++ pbinders_all subs
def pbinders_all : List Pattern → List Id
  | [] => []
  | p :: ps => pbinders p ++ pbinders_all ps
end

mutual
inductive TR :
    List Id → List TypeBinding → Ty → List TypeBinding → Ty → Prop
  | integerType_ {xs tys₁ tys₂} :
      TR xs tys₁ .IntegerType tys₂ .IntegerType
  | booleanType_ {xs tys₁ tys₂} :
      TR xs tys₁ .BooleanType tys₂ .BooleanType
  | unitType_ {xs tys₁ tys₂} :
      TR xs tys₁ .UnitType tys₂ .UnitType
  | charType_ {xs tys₁ tys₂} :
      TR xs tys₁ .CharType tys₂ .CharType
  | realType_ {xs tys₁ tys₂} :
      TR xs tys₁ .RealType tys₂ .RealType
  | stringType_ {xs tys₁ tys₂} :
      TR xs tys₁ .StringType tys₂ .StringType
  | bVType_ {xs tys₁ tys₂} {signed width} :
      TR xs tys₁ (.BVType signed width) tys₂ (.BVType signed width)
  | fPType_ {xs tys₁ tys₂} {exponent significand} :
      TR xs tys₁ (.FPType exponent significand) tys₂ (.FPType exponent significand)
  | roundingModeType_ {xs tys₁ tys₂} :
      TR xs tys₁ .RoundingModeType tys₂ .RoundingModeType
  | free {xs tys₁ tys₂ x} : lookup_type tys₁ x = none → lookup_type tys₂ x = none →
      TR xs tys₁ (.TypeParameter x) tys₂ (.TypeParameter x)
  | unfoldL {xs tys₁ tys₂ x y u uenv U} :
      lookup_type tys₁ x = some (.TypeBinding y u uenv) →
      TR [] uenv u tys₂ U → TR xs tys₁ (.TypeParameter x) tys₂ U
  | unfoldR {xs tys₁ tys₂ x y u uenv T} :
      lookup_type tys₂ x = some (.TypeBinding y u uenv) →
      TR [] tys₁ T uenv u → TR xs tys₁ T tys₂ (.TypeParameter x)
  | tupleType_ {xs tys₁ tys₂} {elems₁ elems₂} :
      TRs xs tys₁ elems₁ tys₂ elems₂ →
      TR xs tys₁ (.TupleType elems₁) tys₂ (.TupleType elems₂)
  | setType_ {xs tys₁ tys₂} {elem₁ elem₂} :
      TR xs tys₁ elem₁ tys₂ elem₂ →
      TR xs tys₁ (.SetType elem₁) tys₂ (.SetType elem₂)
  | bagType_ {xs tys₁ tys₂} {elem₁ elem₂} :
      TR xs tys₁ elem₁ tys₂ elem₂ →
      TR xs tys₁ (.BagType elem₁) tys₂ (.BagType elem₂)
  | mapType_ {xs tys₁ tys₂} {from_₁ from_₂ to₁ to₂} :
      TR xs tys₁ from_₁ tys₂ from_₂ →
      TR xs tys₁ to₁ tys₂ to₂ →
      TR xs tys₁ (.MapType from_₁ to₁) tys₂ (.MapType from_₂ to₂)
  | functionType_ {xs tys₁ tys₂} {from_₁ from_₂ to₁ to₂} :
      TRs xs tys₁ from_₁ tys₂ from_₂ →
      TR xs tys₁ to₁ tys₂ to₂ →
      TR xs tys₁ (.FunctionType from_₁ to₁) tys₂ (.FunctionType from_₂ to₂)
  | aDTType_ {xs tys₁ tys₂} {sort args₁ args₂} :
      TRs [] tys₁ args₁ tys₂ args₂ →
      TR xs tys₁ (.ADTType sort args₁) tys₂ (.ADTType sort args₂)
  | refinementType_ {xs tys₁ tys₂} {id base₁ base₂ prop₁ prop₂} :
      TR xs tys₁ base₁ tys₂ base₂ →
      ER (id :: xs) tys₁ prop₁ tys₂ prop₂ →
      TR xs tys₁ (.RefinementType id base₁ prop₁) tys₂ (.RefinementType id base₂ prop₂)
  | propType_ {xs tys₁ tys₂} :
      TR xs tys₁ .PropType tys₂ .PropType
  | piType_ {xs tys₁ tys₂} {params₁ params₂ to₁ to₂} :
      PRs xs tys₁ params₁ tys₂ params₂ →
      TR (param_ids params₁ ++ xs) tys₁ to₁ tys₂ to₂ →
      TR xs tys₁ (.PiType params₁ to₁) tys₂ (.PiType params₂ to₂)
  | sigmaType_ {xs tys₁ tys₂} {params₁ params₂ to₁ to₂} :
      PRs xs tys₁ params₁ tys₂ params₂ →
      TR (param_ids params₁ ++ xs) tys₁ to₁ tys₂ to₂ →
      TR xs tys₁ (.SigmaType params₁ to₁) tys₂ (.SigmaType params₂ to₂)
  | arrayType_ {xs tys₁ tys₂} {base₁ base₂} :
      TR xs tys₁ base₁ tys₂ base₂ →
      TR xs tys₁ (.ArrayType base₁) tys₂ (.ArrayType base₂)
inductive TRs :
    List Id → List TypeBinding → List Ty → List TypeBinding → List Ty → Prop
  | nil {xs tys₁ tys₂} : TRs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ t u ts us} : TR xs tys₁ t tys₂ u → TRs xs tys₁ ts tys₂ us →
      TRs xs tys₁ (t :: ts) tys₂ (u :: us)
inductive PRs :
    List Id → List TypeBinding → List Param → List TypeBinding → List Param → Prop
  | nil {xs tys₁ tys₂} : PRs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ x t u ps qs} : TR xs tys₁ t tys₂ u →
      PRs (x :: xs) tys₁ ps tys₂ qs →
      PRs xs tys₁ (.Param x t :: ps) tys₂ (.Param x u :: qs)
inductive ER :
    List Id → List TypeBinding → Expr → List TypeBinding → Expr → Prop
  | assume_ {xs tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER xs tys₁ pred₁ tys₂ pred₂ →
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Assume pred₁ body₁) tys₂ (.Assume pred₂ body₂)
  | variable_ {xs tys₁ tys₂ id} : id ∈ xs →
      ER xs tys₁ (.Variable id) tys₂ (.Variable id)
  | let_ {xs tys₁ tys₂} {id value₁ value₂ body₁ body₂} :
      ER xs tys₁ value₁ tys₂ value₂ →
      ER (id :: xs) tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Let id value₁ body₁) tys₂ (.Let id value₂ body₂)
  | application_ {xs tys₁ tys₂} {callee₁ callee₂ args₁ args₂} :
      ER xs tys₁ callee₁ tys₂ callee₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      ER xs tys₁ (.Application callee₁ args₁) tys₂ (.Application callee₂ args₂)
  | lambda_ {xs tys₁ tys₂} {params₁ params₂ body₁ body₂} :
      PRs xs tys₁ params₁ tys₂ params₂ →
      ER (param_ids params₁ ++ xs) tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Lambda params₁ body₁) tys₂ (.Lambda params₂ body₂)
  | forall_ {xs tys₁ tys₂} {params₁ params₂ body₁ body₂} :
      PRs xs tys₁ params₁ tys₂ params₂ →
      ER (param_ids params₁ ++ xs) tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Forall params₁ body₁) tys₂ (.Forall params₂ body₂)
  | uninterpretedCall_ {xs tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      ER xs tys₁ (.UninterpretedCall id tps₁ args₁) tys₂ (.UninterpretedCall id tps₂ args₂)
  | error_ {xs tys₁ tys₂} :
      ER xs tys₁ .Error tys₂ .Error
  | functionInvocation_ {xs tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      ER xs tys₁ (.FunctionInvocation id tps₁ args₁) tys₂ (.FunctionInvocation id tps₂ args₂)
  | ifExpr_ {xs tys₁ tys₂} {cond₁ cond₂ thenn₁ thenn₂ elze₁ elze₂} :
      ER xs tys₁ cond₁ tys₂ cond₂ →
      ER xs tys₁ thenn₁ tys₂ thenn₂ →
      ER xs tys₁ elze₁ tys₂ elze₂ →
      ER xs tys₁ (.IfExpr cond₁ thenn₁ elze₁) tys₂ (.IfExpr cond₂ thenn₂ elze₂)
  | charLiteral_ {xs tys₁ tys₂} {code} :
      ER xs tys₁ (.CharLiteral code) tys₂ (.CharLiteral code)
  | bVLiteral_ {xs tys₁ tys₂} {signed width bits} :
      ER xs tys₁ (.BVLiteral signed width bits) tys₂ (.BVLiteral signed width bits)
  | integerLiteral_ {xs tys₁ tys₂} {value} :
      ER xs tys₁ (.IntegerLiteral value) tys₂ (.IntegerLiteral value)
  | fractionLiteral_ {xs tys₁ tys₂} {num den} :
      ER xs tys₁ (.FractionLiteral num den) tys₂ (.FractionLiteral num den)
  | fPLiteral_ {xs tys₁ tys₂} {exponent significand bits} :
      ER xs tys₁ (.FPLiteral exponent significand bits) tys₂ (.FPLiteral exponent significand bits)
  | booleanLiteral_ {xs tys₁ tys₂} {value} :
      ER xs tys₁ (.BooleanLiteral value) tys₂ (.BooleanLiteral value)
  | stringLiteral_ {xs tys₁ tys₂} {chars} :
      ER xs tys₁ (.StringLiteral chars) tys₂ (.StringLiteral chars)
  | unitLiteral_ {xs tys₁ tys₂} :
      ER xs tys₁ .UnitLiteral tys₂ .UnitLiteral
  | roundNearestTiesToEven_ {xs tys₁ tys₂} :
      ER xs tys₁ .RoundNearestTiesToEven tys₂ .RoundNearestTiesToEven
  | roundNearestTiesToAway_ {xs tys₁ tys₂} :
      ER xs tys₁ .RoundNearestTiesToAway tys₂ .RoundNearestTiesToAway
  | roundTowardPositive_ {xs tys₁ tys₂} :
      ER xs tys₁ .RoundTowardPositive tys₂ .RoundTowardPositive
  | roundTowardNegative_ {xs tys₁ tys₂} :
      ER xs tys₁ .RoundTowardNegative tys₂ .RoundTowardNegative
  | roundTowardZero_ {xs tys₁ tys₂} :
      ER xs tys₁ .RoundTowardZero tys₂ .RoundTowardZero
  | aDT_ {xs tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      ER xs tys₁ (.ADT id tps₁ args₁) tys₂ (.ADT id tps₂ args₂)
  | isConstructor_ {xs tys₁ tys₂} {expr₁ expr₂ id} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.IsConstructor expr₁ id) tys₂ (.IsConstructor expr₂ id)
  | aDTSelector_ {xs tys₁ tys₂} {adt₁ adt₂ selector} :
      ER xs tys₁ adt₁ tys₂ adt₂ →
      ER xs tys₁ (.ADTSelector adt₁ selector) tys₂ (.ADTSelector adt₂ selector)
  | equals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Equals lhs₁ rhs₁) tys₂ (.Equals lhs₂ rhs₂)
  | and_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.And exprs₁) tys₂ (.And exprs₂)
  | or_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.Or exprs₁) tys₂ (.Or exprs₂)
  | implies_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Implies lhs₁ rhs₁) tys₂ (.Implies lhs₂ rhs₂)
  | not_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.Not expr₁) tys₂ (.Not expr₂)
  | stringConcat_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.StringConcat lhs₁ rhs₁) tys₂ (.StringConcat lhs₂ rhs₂)
  | subString_ {xs tys₁ tys₂} {expr₁ expr₂ start₁ start₂ end_₁ end_₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ start₁ tys₂ start₂ →
      ER xs tys₁ end_₁ tys₂ end_₂ →
      ER xs tys₁ (.SubString expr₁ start₁ end_₁) tys₂ (.SubString expr₂ start₂ end_₂)
  | stringLength_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.StringLength expr₁) tys₂ (.StringLength expr₂)
  | plus_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Plus lhs₁ rhs₁) tys₂ (.Plus lhs₂ rhs₂)
  | minus_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Minus lhs₁ rhs₁) tys₂ (.Minus lhs₂ rhs₂)
  | uMinus_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.UMinus expr₁) tys₂ (.UMinus expr₂)
  | times_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Times lhs₁ rhs₁) tys₂ (.Times lhs₂ rhs₂)
  | division_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Division lhs₁ rhs₁) tys₂ (.Division lhs₂ rhs₂)
  | remainder_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Remainder lhs₁ rhs₁) tys₂ (.Remainder lhs₂ rhs₂)
  | modulo_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.Modulo lhs₁ rhs₁) tys₂ (.Modulo lhs₂ rhs₂)
  | lessThan_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.LessThan lhs₁ rhs₁) tys₂ (.LessThan lhs₂ rhs₂)
  | greaterThan_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.GreaterThan lhs₁ rhs₁) tys₂ (.GreaterThan lhs₂ rhs₂)
  | lessEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.LessEquals lhs₁ rhs₁) tys₂ (.LessEquals lhs₂ rhs₂)
  | greaterEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.GreaterEquals lhs₁ rhs₁) tys₂ (.GreaterEquals lhs₂ rhs₂)
  | bVNot_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVNot expr₁) tys₂ (.BVNot expr₂)
  | bVAnd_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVAnd lhs₁ rhs₁) tys₂ (.BVAnd lhs₂ rhs₂)
  | bVOr_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVOr lhs₁ rhs₁) tys₂ (.BVOr lhs₂ rhs₂)
  | bVXor_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVXor lhs₁ rhs₁) tys₂ (.BVXor lhs₂ rhs₂)
  | bVShiftLeft_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVShiftLeft lhs₁ rhs₁) tys₂ (.BVShiftLeft lhs₂ rhs₂)
  | bVAShiftRight_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVAShiftRight lhs₁ rhs₁) tys₂ (.BVAShiftRight lhs₂ rhs₂)
  | bVLShiftRight_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BVLShiftRight lhs₁ rhs₁) tys₂ (.BVLShiftRight lhs₂ rhs₂)
  | bVNarrowingCast_ {xs tys₁ tys₂} {expr₁ expr₂ width} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVNarrowingCast expr₁ width) tys₂ (.BVNarrowingCast expr₂ width)
  | bVWideningCast_ {xs tys₁ tys₂} {expr₁ expr₂ width} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVWideningCast expr₁ width) tys₂ (.BVWideningCast expr₂ width)
  | bVUnsignedToSigned_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVUnsignedToSigned expr₁) tys₂ (.BVUnsignedToSigned expr₂)
  | bVSignedToUnsigned_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVSignedToUnsigned expr₁) tys₂ (.BVSignedToUnsigned expr₂)
  | bVToInt_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.BVToInt expr₁) tys₂ (.BVToInt expr₂)
  | intToBV_ {xs tys₁ tys₂} {width signed expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.IntToBV width signed expr₁) tys₂ (.IntToBV width signed expr₂)
  | fPEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPEquals lhs₁ rhs₁) tys₂ (.FPEquals lhs₂ rhs₂)
  | fPAdd_ {xs tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPAdd rm₁ lhs₁ rhs₁) tys₂ (.FPAdd rm₂ lhs₂ rhs₂)
  | fPSub_ {xs tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPSub rm₁ lhs₁ rhs₁) tys₂ (.FPSub rm₂ lhs₂ rhs₂)
  | fPUMinus_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPUMinus expr₁) tys₂ (.FPUMinus expr₂)
  | fPFMA_ {xs tys₁ tys₂} {rm₁ rm₂ e1₁ e1₂ e2₁ e2₂ e3₁ e3₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ e1₁ tys₂ e1₂ →
      ER xs tys₁ e2₁ tys₂ e2₂ →
      ER xs tys₁ e3₁ tys₂ e3₂ →
      ER xs tys₁ (.FPFMA rm₁ e1₁ e2₁ e3₁) tys₂ (.FPFMA rm₂ e1₂ e2₂ e3₂)
  | fPMul_ {xs tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPMul rm₁ lhs₁ rhs₁) tys₂ (.FPMul rm₂ lhs₂ rhs₂)
  | fPDiv_ {xs tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPDiv rm₁ lhs₁ rhs₁) tys₂ (.FPDiv rm₂ lhs₂ rhs₂)
  | fPAbs_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPAbs expr₁) tys₂ (.FPAbs expr₂)
  | fPMax_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPMax lhs₁ rhs₁) tys₂ (.FPMax lhs₂ rhs₂)
  | fPMin_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPMin lhs₁ rhs₁) tys₂ (.FPMin lhs₂ rhs₂)
  | fPRound_ {xs tys₁ tys₂} {rm₁ rm₂ expr₁ expr₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPRound rm₁ expr₁) tys₂ (.FPRound rm₂ expr₂)
  | sqrt_ {xs tys₁ tys₂} {rm₁ rm₂ expr₁ expr₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.Sqrt rm₁ expr₁) tys₂ (.Sqrt rm₂ expr₂)
  | fPCast_ {xs tys₁ tys₂} {exponent significand rm₁ rm₂ expr₁ expr₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPCast exponent significand rm₁ expr₁) tys₂
        (.FPCast exponent significand rm₂ expr₂)
  | fPFromBinary_ {xs tys₁ tys₂} {exponent significand expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPFromBinary exponent significand expr₁) tys₂
        (.FPFromBinary exponent significand expr₂)
  | fPToBV_ {xs tys₁ tys₂} {width signed rm₁ rm₂ expr₁ expr₂} :
      ER xs tys₁ rm₁ tys₂ rm₂ →
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPToBV width signed rm₁ expr₁) tys₂ (.FPToBV width signed rm₂ expr₂)
  | fPToReal_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPToReal expr₁) tys₂ (.FPToReal expr₂)
  | fPLessThan_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPLessThan lhs₁ rhs₁) tys₂ (.FPLessThan lhs₂ rhs₂)
  | fPGreaterThan_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPGreaterThan lhs₁ rhs₁) tys₂ (.FPGreaterThan lhs₂ rhs₂)
  | fPLessEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPLessEquals lhs₁ rhs₁) tys₂ (.FPLessEquals lhs₂ rhs₂)
  | fPGreaterEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.FPGreaterEquals lhs₁ rhs₁) tys₂ (.FPGreaterEquals lhs₂ rhs₂)
  | fPIsZero_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsZero expr₁) tys₂ (.FPIsZero expr₂)
  | fPIsInfinite_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsInfinite expr₁) tys₂ (.FPIsInfinite expr₂)
  | fPIsNaN_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsNaN expr₁) tys₂ (.FPIsNaN expr₂)
  | fPIsNegative_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsNegative expr₁) tys₂ (.FPIsNegative expr₂)
  | fPIsPositive_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsPositive expr₁) tys₂ (.FPIsPositive expr₂)
  | fPIsNormal_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsNormal expr₁) tys₂ (.FPIsNormal expr₂)
  | fPIsSubnormal_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.FPIsSubnormal expr₁) tys₂ (.FPIsSubnormal expr₂)
  | tuple_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.Tuple exprs₁) tys₂ (.Tuple exprs₂)
  | tupleSelect_ {xs tys₁ tys₂} {tuple₁ tuple₂ index} :
      ER xs tys₁ tuple₁ tys₂ tuple₂ →
      ER xs tys₁ (.TupleSelect tuple₁ index) tys₂ (.TupleSelect tuple₂ index)
  | finiteSet_ {xs tys₁ tys₂} {elems₁ elems₂ base₁ base₂} :
      ERs xs tys₁ elems₁ tys₂ elems₂ →
      TR xs tys₁ base₁ tys₂ base₂ →
      ER xs tys₁ (.FiniteSet elems₁ base₁) tys₂ (.FiniteSet elems₂ base₂)
  | setAdd_ {xs tys₁ tys₂} {set₁ set₂ elem₁ elem₂} :
      ER xs tys₁ set₁ tys₂ set₂ →
      ER xs tys₁ elem₁ tys₂ elem₂ →
      ER xs tys₁ (.SetAdd set₁ elem₁) tys₂ (.SetAdd set₂ elem₂)
  | elementOfSet_ {xs tys₁ tys₂} {elem₁ elem₂ set₁ set₂} :
      ER xs tys₁ elem₁ tys₂ elem₂ →
      ER xs tys₁ set₁ tys₂ set₂ →
      ER xs tys₁ (.ElementOfSet elem₁ set₁) tys₂ (.ElementOfSet elem₂ set₂)
  | subsetOf_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.SubsetOf lhs₁ rhs₁) tys₂ (.SubsetOf lhs₂ rhs₂)
  | setIntersection_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.SetIntersection lhs₁ rhs₁) tys₂ (.SetIntersection lhs₂ rhs₂)
  | setUnion_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.SetUnion lhs₁ rhs₁) tys₂ (.SetUnion lhs₂ rhs₂)
  | setDifference_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.SetDifference lhs₁ rhs₁) tys₂ (.SetDifference lhs₂ rhs₂)
  | finiteBag_ {xs tys₁ tys₂} {elems₁ elems₂ base₁ base₂} :
      EPs xs tys₁ elems₁ tys₂ elems₂ →
      TR xs tys₁ base₁ tys₂ base₂ →
      ER xs tys₁ (.FiniteBag elems₁ base₁) tys₂ (.FiniteBag elems₂ base₂)
  | bagAdd_ {xs tys₁ tys₂} {bag₁ bag₂ elem₁ elem₂} :
      ER xs tys₁ bag₁ tys₂ bag₂ →
      ER xs tys₁ elem₁ tys₂ elem₂ →
      ER xs tys₁ (.BagAdd bag₁ elem₁) tys₂ (.BagAdd bag₂ elem₂)
  | multiplicityInBag_ {xs tys₁ tys₂} {elem₁ elem₂ bag₁ bag₂} :
      ER xs tys₁ elem₁ tys₂ elem₂ →
      ER xs tys₁ bag₁ tys₂ bag₂ →
      ER xs tys₁ (.MultiplicityInBag elem₁ bag₁) tys₂ (.MultiplicityInBag elem₂ bag₂)
  | bagIntersection_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BagIntersection lhs₁ rhs₁) tys₂ (.BagIntersection lhs₂ rhs₂)
  | bagUnion_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BagUnion lhs₁ rhs₁) tys₂ (.BagUnion lhs₂ rhs₂)
  | bagDifference_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.BagDifference lhs₁ rhs₁) tys₂ (.BagDifference lhs₂ rhs₂)
  | finiteMap_ {xs tys₁ tys₂} {pairs₁ pairs₂ default₁ default₂ keys₁ keys₂ values₁ values₂} :
      EPs xs tys₁ pairs₁ tys₂ pairs₂ →
      ER xs tys₁ default₁ tys₂ default₂ →
      TR xs tys₁ keys₁ tys₂ keys₂ →
      TR xs tys₁ values₁ tys₂ values₂ →
      ER xs tys₁ (.FiniteMap pairs₁ default₁ keys₁ values₁) tys₂
        (.FiniteMap pairs₂ default₂ keys₂ values₂)
  | mapApply_ {xs tys₁ tys₂} {map₁ map₂ key₁ key₂} :
      ER xs tys₁ map₁ tys₂ map₂ →
      ER xs tys₁ key₁ tys₂ key₂ →
      ER xs tys₁ (.MapApply map₁ key₁) tys₂ (.MapApply map₂ key₂)
  | mapUpdated_ {xs tys₁ tys₂} {map₁ map₂ key₁ key₂ value₁ value₂} :
      ER xs tys₁ map₁ tys₂ map₂ →
      ER xs tys₁ key₁ tys₂ key₂ →
      ER xs tys₁ value₁ tys₂ value₂ →
      ER xs tys₁ (.MapUpdated map₁ key₁ value₁) tys₂ (.MapUpdated map₂ key₂ value₂)
  | mapMerge_ {xs tys₁ tys₂} {mask₁ mask₂ map1₁ map1₂ map2₁ map2₂} :
      ER xs tys₁ mask₁ tys₂ mask₂ →
      ER xs tys₁ map1₁ tys₂ map1₂ →
      ER xs tys₁ map2₁ tys₂ map2₂ →
      ER xs tys₁ (.MapMerge mask₁ map1₁ map2₁) tys₂ (.MapMerge mask₂ map1₂ map2₂)
  | propAnd_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.PropAnd exprs₁) tys₂ (.PropAnd exprs₂)
  | propOr_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.PropOr exprs₁) tys₂ (.PropOr exprs₂)
  | propImplies_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.PropImplies lhs₁ rhs₁) tys₂ (.PropImplies lhs₂ rhs₂)
  | propNot_ {xs tys₁ tys₂} {expr₁ expr₂} :
      ER xs tys₁ expr₁ tys₂ expr₂ →
      ER xs tys₁ (.PropNot expr₁) tys₂ (.PropNot expr₂)
  | propEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.PropEquals lhs₁ rhs₁) tys₂ (.PropEquals lhs₂ rhs₂)
  | propIf_ {xs tys₁ tys₂} {cond₁ cond₂ thenn₁ thenn₂ elze₁ elze₂} :
      ER xs tys₁ cond₁ tys₂ cond₂ →
      ER xs tys₁ thenn₁ tys₂ thenn₂ →
      ER xs tys₁ elze₁ tys₂ elze₂ →
      ER xs tys₁ (.PropIf cond₁ thenn₁ elze₁) tys₂ (.PropIf cond₂ thenn₂ elze₂)
  | propAssume_ {xs tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER xs tys₁ pred₁ tys₂ pred₂ →
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.PropAssume pred₁ body₁) tys₂ (.PropAssume pred₂ body₂)
  | extEquals_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.ExtEquals lhs₁ rhs₁) tys₂ (.ExtEquals lhs₂ rhs₂)
  | noTree_ {xs tys₁ tys₂} :
      ER xs tys₁ .NoTree tys₂ .NoTree
  | choose_ {xs tys₁ tys₂} {res tps₁ tps₂ args₁ args₂ tpe₁ tpe₂ pred₁ pred₂} :
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      TR xs tys₁ tpe₁ tys₂ tpe₂ →
      ER (res :: xs) tys₁ pred₁ tys₂ pred₂ →
      ER xs tys₁ (.Choose res tps₁ args₁ tpe₁ pred₁) tys₂ (.Choose res tps₂ args₂ tpe₂ pred₂)
  | require_ {xs tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER xs tys₁ pred₁ tys₂ pred₂ →
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Require pred₁ body₁) tys₂ (.Require pred₂ body₂)
  | annotated_ {xs tys₁ tys₂} {body₁ body₂} :
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Annotated body₁) tys₂ (.Annotated body₂)
  | ensuring_ {xs tys₁ tys₂} {body₁ body₂ res post₁ post₂} :
      ER xs tys₁ body₁ tys₂ body₂ →
      ER (res :: xs) tys₁ post₁ tys₂ post₂ →
      ER xs tys₁ (.Ensuring body₁ res post₁) tys₂ (.Ensuring body₂ res post₂)
  | assert_ {xs tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER xs tys₁ pred₁ tys₂ pred₂ →
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Assert pred₁ body₁) tys₂ (.Assert pred₂ body₂)
  | matchExpr_ {xs tys₁ tys₂} {scrutinee₁ scrutinee₂ cases₁ cases₂} :
      ER xs tys₁ scrutinee₁ tys₂ scrutinee₂ →
      MCs xs tys₁ cases₁ tys₂ cases₂ →
      ER xs tys₁ (.MatchExpr scrutinee₁ cases₁) tys₂ (.MatchExpr scrutinee₂ cases₂)
  | passes_ {xs tys₁ tys₂} {in_₁ in_₂ out₁ out₂ cases₁ cases₂} :
      ER xs tys₁ in_₁ tys₂ in_₂ →
      ER xs tys₁ out₁ tys₂ out₂ →
      MCs xs tys₁ cases₁ tys₂ cases₂ →
      ER xs tys₁ (.Passes in_₁ out₁ cases₁) tys₂ (.Passes in_₂ out₂ cases₂)
  | jVMDivision_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.JVMDivision lhs₁ rhs₁) tys₂ (.JVMDivision lhs₂ rhs₂)
  | jVMRemainder_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.JVMRemainder lhs₁ rhs₁) tys₂ (.JVMRemainder lhs₂ rhs₂)
  | jVMShiftLeft_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.JVMShiftLeft lhs₁ rhs₁) tys₂ (.JVMShiftLeft lhs₂ rhs₂)
  | jVMAShiftRight_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.JVMAShiftRight lhs₁ rhs₁) tys₂ (.JVMAShiftRight lhs₂ rhs₂)
  | jVMLShiftRight_ {xs tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER xs tys₁ lhs₁ tys₂ lhs₂ →
      ER xs tys₁ rhs₁ tys₂ rhs₂ →
      ER xs tys₁ (.JVMLShiftRight lhs₁ rhs₁) tys₂ (.JVMLShiftRight lhs₂ rhs₂)
  | finiteArray_ {xs tys₁ tys₂} {elems₁ elems₂} :
      ERs xs tys₁ elems₁ tys₂ elems₂ →
      ER xs tys₁ (.FiniteArray elems₁) tys₂ (.FiniteArray elems₂)
  | largeArray_ {xs tys₁ tys₂} {elems₁ elems₂ default₁ default₂ size₁ size₂} :
      AEs xs tys₁ elems₁ tys₂ elems₂ →
      ER xs tys₁ default₁ tys₂ default₂ →
      ER xs tys₁ size₁ tys₂ size₂ →
      ER xs tys₁ (.LargeArray elems₁ default₁ size₁) tys₂ (.LargeArray elems₂ default₂ size₂)
  | arraySelect_ {xs tys₁ tys₂} {array₁ array₂ index₁ index₂} :
      ER xs tys₁ array₁ tys₂ array₂ →
      ER xs tys₁ index₁ tys₂ index₂ →
      ER xs tys₁ (.ArraySelect array₁ index₁) tys₂ (.ArraySelect array₂ index₂)
  | arrayUpdated_ {xs tys₁ tys₂} {array₁ array₂ index₁ index₂ value₁ value₂} :
      ER xs tys₁ array₁ tys₂ array₂ →
      ER xs tys₁ index₁ tys₂ index₂ →
      ER xs tys₁ value₁ tys₂ value₂ →
      ER xs tys₁ (.ArrayUpdated array₁ index₁ value₁) tys₂ (.ArrayUpdated array₂ index₂ value₂)
  | arrayLength_ {xs tys₁ tys₂} {array₁ array₂} :
      ER xs tys₁ array₁ tys₂ array₂ →
      ER xs tys₁ (.ArrayLength array₁) tys₂ (.ArrayLength array₂)
  | decreases_ {xs tys₁ tys₂} {body₁ body₂} :
      ER xs tys₁ body₁ tys₂ body₂ →
      ER xs tys₁ (.Decreases body₁) tys₂ (.Decreases body₂)
  | max_ {xs tys₁ tys₂} {exprs₁ exprs₂} :
      ERs xs tys₁ exprs₁ tys₂ exprs₂ →
      ER xs tys₁ (.Max exprs₁) tys₂ (.Max exprs₂)
  | sizedADT_ {xs tys₁ tys₂} {id tps₁ tps₂ args₁ args₂ size₁ size₂} :
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      ERs xs tys₁ args₁ tys₂ args₂ →
      ER xs tys₁ size₁ tys₂ size₂ →
      ER xs tys₁ (.SizedADT id tps₁ args₁ size₁) tys₂ (.SizedADT id tps₂ args₂ size₂)
inductive ERs :
    List Id → List TypeBinding → List Expr → List TypeBinding → List Expr → Prop
  | nil {xs tys₁ tys₂} : ERs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ e f es fs} : ER xs tys₁ e tys₂ f → ERs xs tys₁ es tys₂ fs →
      ERs xs tys₁ (e :: es) tys₂ (f :: fs)
inductive OE :
    List Id → List TypeBinding → Option Expr → List TypeBinding → Option Expr → Prop
  | none {xs tys₁ tys₂} : OE xs tys₁ none tys₂ none
  | some {xs tys₁ tys₂ e f} : ER xs tys₁ e tys₂ f → OE xs tys₁ (some e) tys₂ (some f)
inductive EPs :
    List Id → List TypeBinding → List ExprPair → List TypeBinding → List ExprPair → Prop
  | nil {xs tys₁ tys₂} : EPs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ a b c d es fs} : ER xs tys₁ a tys₂ c → ER xs tys₁ b tys₂ d →
      EPs xs tys₁ es tys₂ fs → EPs xs tys₁ (.ExprPair a b :: es) tys₂ (.ExprPair c d :: fs)
inductive AEs :
    List Id → List TypeBinding → List ArrayEntry → List TypeBinding → List ArrayEntry → Prop
  | nil {xs tys₁ tys₂} : AEs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ i a b es fs} : ER xs tys₁ a tys₂ b → AEs xs tys₁ es tys₂ fs →
      AEs xs tys₁ (.ArrayEntry i a :: es) tys₂ (.ArrayEntry i b :: fs)
inductive MCs :
    List Id → List TypeBinding → List MatchCase → List TypeBinding → List MatchCase → Prop
  | nil {xs tys₁ tys₂} : MCs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ p q g h a b cs ds} : PT xs tys₁ p tys₂ q →
      OE (pbinders p ++ xs) tys₁ g tys₂ h → ER (pbinders p ++ xs) tys₁ a tys₂ b →
      MCs xs tys₁ cs tys₂ ds →
      MCs xs tys₁ (.MatchCase p g a :: cs) tys₂ (.MatchCase q h b :: ds)
inductive PT :
    List Id → List TypeBinding → Pattern → List TypeBinding → Pattern → Prop
  | wildcardPattern_ {xs tys₁ tys₂} {binder} :
      PT xs tys₁ (.WildcardPattern binder) tys₂ (.WildcardPattern binder)
  | aDTPattern_ {xs tys₁ tys₂} {binder id subs₁ subs₂} :
      PTs xs tys₁ subs₁ tys₂ subs₂ →
      PT xs tys₁ (.ADTPattern binder id subs₁) tys₂ (.ADTPattern binder id subs₂)
  | tuplePattern_ {xs tys₁ tys₂} {binder subs₁ subs₂} :
      PTs xs tys₁ subs₁ tys₂ subs₂ →
      PT xs tys₁ (.TuplePattern binder subs₁) tys₂ (.TuplePattern binder subs₂)
  | literalPattern_ {xs tys₁ tys₂} {binder lit₁ lit₂} :
      ER xs tys₁ lit₁ tys₂ lit₂ →
      PT xs tys₁ (.LiteralPattern binder lit₁) tys₂ (.LiteralPattern binder lit₂)
  | alternativePattern_ {xs tys₁ tys₂} {binder subs₁ subs₂} :
      PTs xs tys₁ subs₁ tys₂ subs₂ →
      PT xs tys₁ (.AlternativePattern binder subs₁) tys₂ (.AlternativePattern binder subs₂)
  | refinementPattern_ {xs tys₁ tys₂} {underlying₁ underlying₂ param pred₁ pred₂} :
      PT xs tys₁ underlying₁ tys₂ underlying₂ →
      ER (param :: xs) tys₁ pred₁ tys₂ pred₂ →
      PT xs tys₁ (.RefinementPattern underlying₁ param pred₁) tys₂
        (.RefinementPattern underlying₂ param pred₂)
  | unapplyPattern_ {xs tys₁ tys₂} {binder recs₁ recs₂ id tps₁ tps₂ is_empty is_empty_tps₁ is_empty_tps₂ get get_tps₁ get_tps₂ subs₁ subs₂} :
      ERs xs tys₁ recs₁ tys₂ recs₂ →
      TRs [] tys₁ tps₁ tys₂ tps₂ →
      TRs [] tys₁ is_empty_tps₁ tys₂ is_empty_tps₂ →
      TRs [] tys₁ get_tps₁ tys₂ get_tps₂ →
      PTs xs tys₁ subs₁ tys₂ subs₂ →
      PT xs tys₁ (.UnapplyPattern binder recs₁ id tps₁ is_empty is_empty_tps₁ get get_tps₁ subs₁) tys₂
        (.UnapplyPattern binder recs₂ id tps₂ is_empty is_empty_tps₂ get get_tps₂ subs₂)
inductive PTs :
    List Id → List TypeBinding → List Pattern → List TypeBinding → List Pattern → Prop
  | nil {xs tys₁ tys₂} : PTs xs tys₁ [] tys₂ []
  | cons {xs tys₁ tys₂ p q ps qs} : PT xs tys₁ p tys₂ q → PTs xs tys₁ ps tys₂ qs →
      PTs xs tys₁ (p :: ps) tys₂ (q :: qs)
end

end Stainless.Instance
