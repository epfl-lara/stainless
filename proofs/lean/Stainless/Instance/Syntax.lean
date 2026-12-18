/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# The same up to type instantiation: types and expressions

Two types, read in two type environments, are the same up to the instantiation of type
parameters (`TR`) when unfolding the type parameters that the environments bind makes them the
same. So are two expressions (`ER`) that differ only in such types. The relations are of the
types and the expressions whose free variables are in a scope, which the binders extend.

The relations follow the datatypes of the semantics, one rule per constructor, apart from the
rules of variables, which are in the scope, and of type parameters. Two type parameters that
the environments bind to such types are the same (`TR.param`), as are two occurrences of one
that neither binds (`TR.free`). The semantics reads the type that an environment binds a type
parameter to without variables. So type arguments, which both sides read so, are related with
every variable in scope, and where only one side unfolds a type parameter (`TR.unfoldL`,
`TR.unfoldR`) the types are related with none in scope. There the type that it stands for
has no refinement, as the semantics types the arguments of a function at the erased types of its
parameters, where a type parameter isn't erased.
-/

namespace Stainless.Instance
open Stainless.Semantics

/-- The variables in scope. -/
abbrev Scope := Id → Prop

/-- No variable is in scope. -/
def Scope.none : Scope := fun _ => False

/-- Every variable is in scope. -/
def Scope.all : Scope := fun _ => True

/-- The scope with one more variable. -/
def Scope.bind (S : Scope) (x : Id) : Scope := fun y => y = x ∨ S y

/-- The scope with more variables. -/
def Scope.binds (S : Scope) (xs : List Id) : Scope := fun y => y ∈ xs ∨ S y

theorem Scope.bind_mono {S S' : Scope} {x : Id} (h : ∀ y, S y → S' y) :
    ∀ y, S.bind x y → S'.bind x y := fun y hy => hy.imp id (h y)

theorem Scope.binds_mono {S S' : Scope} {xs : List Id} (h : ∀ y, S y → S' y) :
    ∀ y, S.binds xs y → S'.binds xs y := fun y hy => hy.imp id (h y)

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
    Scope → List TypeBinding → Ty → List TypeBinding → Ty → Prop
  | free {S tys₁ tys₂ x} : lookup_type tys₁ x = none → lookup_type tys₂ x = none →
      TR S tys₁ (.TypeParameter x) tys₂ (.TypeParameter x)
  | param {S tys₁ tys₂ x y a b u uenv w wenv} :
      lookup_type tys₁ x = some (.TypeBinding a u uenv) →
      lookup_type tys₂ y = some (.TypeBinding b w wenv) →
      TR Scope.all uenv u wenv w → TR S tys₁ (.TypeParameter x) tys₂ (.TypeParameter y)
  | unfoldL {S tys₁ tys₂ x a u uenv U} :
      lookup_type tys₁ x = some (.TypeBinding a u uenv) → erase u = u →
      TR Scope.none uenv u tys₂ U → TR S tys₁ (.TypeParameter x) tys₂ U
  | unfoldR {S tys₁ tys₂ x a u uenv T} :
      lookup_type tys₂ x = some (.TypeBinding a u uenv) → erase u = u →
      TR Scope.none tys₁ T uenv u → TR S tys₁ T tys₂ (.TypeParameter x)
  | integerType_ {S tys₁ tys₂} :
      TR S tys₁ .IntegerType tys₂ .IntegerType
  | booleanType_ {S tys₁ tys₂} :
      TR S tys₁ .BooleanType tys₂ .BooleanType
  | unitType_ {S tys₁ tys₂} :
      TR S tys₁ .UnitType tys₂ .UnitType
  | charType_ {S tys₁ tys₂} :
      TR S tys₁ .CharType tys₂ .CharType
  | realType_ {S tys₁ tys₂} :
      TR S tys₁ .RealType tys₂ .RealType
  | stringType_ {S tys₁ tys₂} :
      TR S tys₁ .StringType tys₂ .StringType
  | bVType_ {S tys₁ tys₂} {signed width} :
      TR S tys₁ (.BVType signed width) tys₂ (.BVType signed width)
  | fPType_ {S tys₁ tys₂} {exponent significand} :
      TR S tys₁ (.FPType exponent significand) tys₂ (.FPType exponent significand)
  | roundingModeType_ {S tys₁ tys₂} :
      TR S tys₁ .RoundingModeType tys₂ .RoundingModeType
  | tupleType_ {S tys₁ tys₂} {elems₁ elems₂} :
      TRs S tys₁ elems₁ tys₂ elems₂ →
      TR S tys₁ (.TupleType elems₁) tys₂ (.TupleType elems₂)
  | setType_ {S tys₁ tys₂} {elem₁ elem₂} :
      TR S tys₁ elem₁ tys₂ elem₂ →
      TR S tys₁ (.SetType elem₁) tys₂ (.SetType elem₂)
  | bagType_ {S tys₁ tys₂} {elem₁ elem₂} :
      TR S tys₁ elem₁ tys₂ elem₂ →
      TR S tys₁ (.BagType elem₁) tys₂ (.BagType elem₂)
  | mapType_ {S tys₁ tys₂} {from_₁ from_₂ to₁ to₂} :
      TR S tys₁ from_₁ tys₂ from_₂ →
      TR S tys₁ to₁ tys₂ to₂ →
      TR S tys₁ (.MapType from_₁ to₁) tys₂ (.MapType from_₂ to₂)
  | functionType_ {S tys₁ tys₂} {from_₁ from_₂ to₁ to₂} :
      TRs S tys₁ from_₁ tys₂ from_₂ →
      TR S tys₁ to₁ tys₂ to₂ →
      TR S tys₁ (.FunctionType from_₁ to₁) tys₂ (.FunctionType from_₂ to₂)
  | aDTType_ {S tys₁ tys₂} {sort args₁ args₂} :
      TRs Scope.all tys₁ args₁ tys₂ args₂ →
      TR S tys₁ (.ADTType sort args₁) tys₂ (.ADTType sort args₂)
  | refinementType_ {S tys₁ tys₂} {id base₁ base₂ prop₁ prop₂} :
      TR S tys₁ base₁ tys₂ base₂ →
      ER (S.bind id) tys₁ prop₁ tys₂ prop₂ →
      TR S tys₁ (.RefinementType id base₁ prop₁) tys₂ (.RefinementType id base₂ prop₂)
  | propType_ {S tys₁ tys₂} :
      TR S tys₁ .PropType tys₂ .PropType
  | piType_ {S tys₁ tys₂} {params₁ params₂ to₁ to₂} :
      PRs S tys₁ params₁ tys₂ params₂ →
      TR (S.binds (param_ids params₁)) tys₁ to₁ tys₂ to₂ →
      TR S tys₁ (.PiType params₁ to₁) tys₂ (.PiType params₂ to₂)
  | sigmaType_ {S tys₁ tys₂} {params₁ params₂ to₁ to₂} :
      PRs S tys₁ params₁ tys₂ params₂ →
      TR (S.binds (param_ids params₁)) tys₁ to₁ tys₂ to₂ →
      TR S tys₁ (.SigmaType params₁ to₁) tys₂ (.SigmaType params₂ to₂)
  | arrayType_ {S tys₁ tys₂} {base₁ base₂} :
      TR S tys₁ base₁ tys₂ base₂ →
      TR S tys₁ (.ArrayType base₁) tys₂ (.ArrayType base₂)
inductive TRs :
    Scope → List TypeBinding → List Ty → List TypeBinding → List Ty → Prop
  | nil {S tys₁ tys₂} : TRs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ t u ts us} : TR S tys₁ t tys₂ u → TRs S tys₁ ts tys₂ us →
      TRs S tys₁ (t :: ts) tys₂ (u :: us)
inductive PRs :
    Scope → List TypeBinding → List Param → List TypeBinding → List Param → Prop
  | nil {S tys₁ tys₂} : PRs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ x t u ps qs} : TR S tys₁ t tys₂ u →
      PRs (S.bind x) tys₁ ps tys₂ qs →
      PRs S tys₁ (.Param x t :: ps) tys₂ (.Param x u :: qs)
inductive ER :
    Scope → List TypeBinding → Expr → List TypeBinding → Expr → Prop
  | variable_ {S tys₁ tys₂ id} : S id →
      ER S tys₁ (.Variable id) tys₂ (.Variable id)
  | assume_ {S tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER S tys₁ pred₁ tys₂ pred₂ →
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Assume pred₁ body₁) tys₂ (.Assume pred₂ body₂)
  | let_ {S tys₁ tys₂} {id value₁ value₂ body₁ body₂} :
      ER S tys₁ value₁ tys₂ value₂ →
      ER (S.bind id) tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Let id value₁ body₁) tys₂ (.Let id value₂ body₂)
  | application_ {S tys₁ tys₂} {callee₁ callee₂ args₁ args₂} :
      ER S tys₁ callee₁ tys₂ callee₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      ER S tys₁ (.Application callee₁ args₁) tys₂ (.Application callee₂ args₂)
  | lambda_ {S tys₁ tys₂} {params₁ params₂ body₁ body₂} :
      PRs S tys₁ params₁ tys₂ params₂ →
      ER (S.binds (param_ids params₁)) tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Lambda params₁ body₁) tys₂ (.Lambda params₂ body₂)
  | forall_ {S tys₁ tys₂} {params₁ params₂ body₁ body₂} :
      PRs S tys₁ params₁ tys₂ params₂ →
      ER (S.binds (param_ids params₁)) tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Forall params₁ body₁) tys₂ (.Forall params₂ body₂)
  | uninterpretedCall_ {S tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      ER S tys₁ (.UninterpretedCall id tps₁ args₁) tys₂ (.UninterpretedCall id tps₂ args₂)
  | error_ {S tys₁ tys₂} :
      ER S tys₁ .Error tys₂ .Error
  | functionInvocation_ {S tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      ER S tys₁ (.FunctionInvocation id tps₁ args₁) tys₂ (.FunctionInvocation id tps₂ args₂)
  | ifExpr_ {S tys₁ tys₂} {cond₁ cond₂ thenn₁ thenn₂ elze₁ elze₂} :
      ER S tys₁ cond₁ tys₂ cond₂ →
      ER S tys₁ thenn₁ tys₂ thenn₂ →
      ER S tys₁ elze₁ tys₂ elze₂ →
      ER S tys₁ (.IfExpr cond₁ thenn₁ elze₁) tys₂ (.IfExpr cond₂ thenn₂ elze₂)
  | charLiteral_ {S tys₁ tys₂} {code} :
      ER S tys₁ (.CharLiteral code) tys₂ (.CharLiteral code)
  | bVLiteral_ {S tys₁ tys₂} {signed width bits} :
      ER S tys₁ (.BVLiteral signed width bits) tys₂ (.BVLiteral signed width bits)
  | integerLiteral_ {S tys₁ tys₂} {value} :
      ER S tys₁ (.IntegerLiteral value) tys₂ (.IntegerLiteral value)
  | fractionLiteral_ {S tys₁ tys₂} {num den} :
      ER S tys₁ (.FractionLiteral num den) tys₂ (.FractionLiteral num den)
  | fPLiteral_ {S tys₁ tys₂} {exponent significand bits} :
      ER S tys₁ (.FPLiteral exponent significand bits) tys₂ (.FPLiteral exponent significand bits)
  | booleanLiteral_ {S tys₁ tys₂} {value} :
      ER S tys₁ (.BooleanLiteral value) tys₂ (.BooleanLiteral value)
  | stringLiteral_ {S tys₁ tys₂} {chars} :
      ER S tys₁ (.StringLiteral chars) tys₂ (.StringLiteral chars)
  | unitLiteral_ {S tys₁ tys₂} :
      ER S tys₁ .UnitLiteral tys₂ .UnitLiteral
  | roundNearestTiesToEven_ {S tys₁ tys₂} :
      ER S tys₁ .RoundNearestTiesToEven tys₂ .RoundNearestTiesToEven
  | roundNearestTiesToAway_ {S tys₁ tys₂} :
      ER S tys₁ .RoundNearestTiesToAway tys₂ .RoundNearestTiesToAway
  | roundTowardPositive_ {S tys₁ tys₂} :
      ER S tys₁ .RoundTowardPositive tys₂ .RoundTowardPositive
  | roundTowardNegative_ {S tys₁ tys₂} :
      ER S tys₁ .RoundTowardNegative tys₂ .RoundTowardNegative
  | roundTowardZero_ {S tys₁ tys₂} :
      ER S tys₁ .RoundTowardZero tys₂ .RoundTowardZero
  | aDT_ {S tys₁ tys₂} {id tps₁ tps₂ args₁ args₂} :
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      ER S tys₁ (.ADT id tps₁ args₁) tys₂ (.ADT id tps₂ args₂)
  | isConstructor_ {S tys₁ tys₂} {expr₁ expr₂ id} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.IsConstructor expr₁ id) tys₂ (.IsConstructor expr₂ id)
  | aDTSelector_ {S tys₁ tys₂} {adt₁ adt₂ selector} :
      ER S tys₁ adt₁ tys₂ adt₂ →
      ER S tys₁ (.ADTSelector adt₁ selector) tys₂ (.ADTSelector adt₂ selector)
  | equals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Equals lhs₁ rhs₁) tys₂ (.Equals lhs₂ rhs₂)
  | and_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.And exprs₁) tys₂ (.And exprs₂)
  | or_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.Or exprs₁) tys₂ (.Or exprs₂)
  | implies_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Implies lhs₁ rhs₁) tys₂ (.Implies lhs₂ rhs₂)
  | not_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.Not expr₁) tys₂ (.Not expr₂)
  | stringConcat_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.StringConcat lhs₁ rhs₁) tys₂ (.StringConcat lhs₂ rhs₂)
  | subString_ {S tys₁ tys₂} {expr₁ expr₂ start₁ start₂ end_₁ end_₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ start₁ tys₂ start₂ →
      ER S tys₁ end_₁ tys₂ end_₂ →
      ER S tys₁ (.SubString expr₁ start₁ end_₁) tys₂ (.SubString expr₂ start₂ end_₂)
  | stringLength_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.StringLength expr₁) tys₂ (.StringLength expr₂)
  | plus_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Plus lhs₁ rhs₁) tys₂ (.Plus lhs₂ rhs₂)
  | minus_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Minus lhs₁ rhs₁) tys₂ (.Minus lhs₂ rhs₂)
  | uMinus_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.UMinus expr₁) tys₂ (.UMinus expr₂)
  | times_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Times lhs₁ rhs₁) tys₂ (.Times lhs₂ rhs₂)
  | division_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Division lhs₁ rhs₁) tys₂ (.Division lhs₂ rhs₂)
  | remainder_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Remainder lhs₁ rhs₁) tys₂ (.Remainder lhs₂ rhs₂)
  | modulo_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.Modulo lhs₁ rhs₁) tys₂ (.Modulo lhs₂ rhs₂)
  | lessThan_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.LessThan lhs₁ rhs₁) tys₂ (.LessThan lhs₂ rhs₂)
  | greaterThan_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.GreaterThan lhs₁ rhs₁) tys₂ (.GreaterThan lhs₂ rhs₂)
  | lessEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.LessEquals lhs₁ rhs₁) tys₂ (.LessEquals lhs₂ rhs₂)
  | greaterEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.GreaterEquals lhs₁ rhs₁) tys₂ (.GreaterEquals lhs₂ rhs₂)
  | bVNot_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVNot expr₁) tys₂ (.BVNot expr₂)
  | bVAnd_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVAnd lhs₁ rhs₁) tys₂ (.BVAnd lhs₂ rhs₂)
  | bVOr_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVOr lhs₁ rhs₁) tys₂ (.BVOr lhs₂ rhs₂)
  | bVXor_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVXor lhs₁ rhs₁) tys₂ (.BVXor lhs₂ rhs₂)
  | bVShiftLeft_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVShiftLeft lhs₁ rhs₁) tys₂ (.BVShiftLeft lhs₂ rhs₂)
  | bVAShiftRight_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVAShiftRight lhs₁ rhs₁) tys₂ (.BVAShiftRight lhs₂ rhs₂)
  | bVLShiftRight_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BVLShiftRight lhs₁ rhs₁) tys₂ (.BVLShiftRight lhs₂ rhs₂)
  | bVNarrowingCast_ {S tys₁ tys₂} {expr₁ expr₂ width} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVNarrowingCast expr₁ width) tys₂ (.BVNarrowingCast expr₂ width)
  | bVWideningCast_ {S tys₁ tys₂} {expr₁ expr₂ width} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVWideningCast expr₁ width) tys₂ (.BVWideningCast expr₂ width)
  | bVUnsignedToSigned_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVUnsignedToSigned expr₁) tys₂ (.BVUnsignedToSigned expr₂)
  | bVSignedToUnsigned_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVSignedToUnsigned expr₁) tys₂ (.BVSignedToUnsigned expr₂)
  | bVToInt_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.BVToInt expr₁) tys₂ (.BVToInt expr₂)
  | intToBV_ {S tys₁ tys₂} {width signed expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.IntToBV width signed expr₁) tys₂ (.IntToBV width signed expr₂)
  | fPEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPEquals lhs₁ rhs₁) tys₂ (.FPEquals lhs₂ rhs₂)
  | fPAdd_ {S tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPAdd rm₁ lhs₁ rhs₁) tys₂ (.FPAdd rm₂ lhs₂ rhs₂)
  | fPSub_ {S tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPSub rm₁ lhs₁ rhs₁) tys₂ (.FPSub rm₂ lhs₂ rhs₂)
  | fPUMinus_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPUMinus expr₁) tys₂ (.FPUMinus expr₂)
  | fPFMA_ {S tys₁ tys₂} {rm₁ rm₂ e1₁ e1₂ e2₁ e2₂ e3₁ e3₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ e1₁ tys₂ e1₂ →
      ER S tys₁ e2₁ tys₂ e2₂ →
      ER S tys₁ e3₁ tys₂ e3₂ →
      ER S tys₁ (.FPFMA rm₁ e1₁ e2₁ e3₁) tys₂ (.FPFMA rm₂ e1₂ e2₂ e3₂)
  | fPMul_ {S tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPMul rm₁ lhs₁ rhs₁) tys₂ (.FPMul rm₂ lhs₂ rhs₂)
  | fPDiv_ {S tys₁ tys₂} {rm₁ rm₂ lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPDiv rm₁ lhs₁ rhs₁) tys₂ (.FPDiv rm₂ lhs₂ rhs₂)
  | fPAbs_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPAbs expr₁) tys₂ (.FPAbs expr₂)
  | fPMax_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPMax lhs₁ rhs₁) tys₂ (.FPMax lhs₂ rhs₂)
  | fPMin_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPMin lhs₁ rhs₁) tys₂ (.FPMin lhs₂ rhs₂)
  | fPRound_ {S tys₁ tys₂} {rm₁ rm₂ expr₁ expr₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPRound rm₁ expr₁) tys₂ (.FPRound rm₂ expr₂)
  | sqrt_ {S tys₁ tys₂} {rm₁ rm₂ expr₁ expr₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.Sqrt rm₁ expr₁) tys₂ (.Sqrt rm₂ expr₂)
  | fPCast_ {S tys₁ tys₂} {exponent significand rm₁ rm₂ expr₁ expr₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPCast exponent significand rm₁ expr₁) tys₂
        (.FPCast exponent significand rm₂ expr₂)
  | fPFromBinary_ {S tys₁ tys₂} {exponent significand expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPFromBinary exponent significand expr₁) tys₂
        (.FPFromBinary exponent significand expr₂)
  | fPToBV_ {S tys₁ tys₂} {width signed rm₁ rm₂ expr₁ expr₂} :
      ER S tys₁ rm₁ tys₂ rm₂ →
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPToBV width signed rm₁ expr₁) tys₂ (.FPToBV width signed rm₂ expr₂)
  | fPToReal_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPToReal expr₁) tys₂ (.FPToReal expr₂)
  | fPLessThan_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPLessThan lhs₁ rhs₁) tys₂ (.FPLessThan lhs₂ rhs₂)
  | fPGreaterThan_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPGreaterThan lhs₁ rhs₁) tys₂ (.FPGreaterThan lhs₂ rhs₂)
  | fPLessEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPLessEquals lhs₁ rhs₁) tys₂ (.FPLessEquals lhs₂ rhs₂)
  | fPGreaterEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.FPGreaterEquals lhs₁ rhs₁) tys₂ (.FPGreaterEquals lhs₂ rhs₂)
  | fPIsZero_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsZero expr₁) tys₂ (.FPIsZero expr₂)
  | fPIsInfinite_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsInfinite expr₁) tys₂ (.FPIsInfinite expr₂)
  | fPIsNaN_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsNaN expr₁) tys₂ (.FPIsNaN expr₂)
  | fPIsNegative_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsNegative expr₁) tys₂ (.FPIsNegative expr₂)
  | fPIsPositive_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsPositive expr₁) tys₂ (.FPIsPositive expr₂)
  | fPIsNormal_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsNormal expr₁) tys₂ (.FPIsNormal expr₂)
  | fPIsSubnormal_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.FPIsSubnormal expr₁) tys₂ (.FPIsSubnormal expr₂)
  | tuple_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.Tuple exprs₁) tys₂ (.Tuple exprs₂)
  | tupleSelect_ {S tys₁ tys₂} {tuple₁ tuple₂ index} :
      ER S tys₁ tuple₁ tys₂ tuple₂ →
      ER S tys₁ (.TupleSelect tuple₁ index) tys₂ (.TupleSelect tuple₂ index)
  | finiteSet_ {S tys₁ tys₂} {elems₁ elems₂ base₁ base₂} :
      ERs S tys₁ elems₁ tys₂ elems₂ →
      TR S tys₁ base₁ tys₂ base₂ →
      ER S tys₁ (.FiniteSet elems₁ base₁) tys₂ (.FiniteSet elems₂ base₂)
  | setAdd_ {S tys₁ tys₂} {set₁ set₂ elem₁ elem₂} :
      ER S tys₁ set₁ tys₂ set₂ →
      ER S tys₁ elem₁ tys₂ elem₂ →
      ER S tys₁ (.SetAdd set₁ elem₁) tys₂ (.SetAdd set₂ elem₂)
  | elementOfSet_ {S tys₁ tys₂} {elem₁ elem₂ set₁ set₂} :
      ER S tys₁ elem₁ tys₂ elem₂ →
      ER S tys₁ set₁ tys₂ set₂ →
      ER S tys₁ (.ElementOfSet elem₁ set₁) tys₂ (.ElementOfSet elem₂ set₂)
  | subsetOf_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.SubsetOf lhs₁ rhs₁) tys₂ (.SubsetOf lhs₂ rhs₂)
  | setIntersection_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.SetIntersection lhs₁ rhs₁) tys₂ (.SetIntersection lhs₂ rhs₂)
  | setUnion_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.SetUnion lhs₁ rhs₁) tys₂ (.SetUnion lhs₂ rhs₂)
  | setDifference_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.SetDifference lhs₁ rhs₁) tys₂ (.SetDifference lhs₂ rhs₂)
  | finiteBag_ {S tys₁ tys₂} {elems₁ elems₂ base₁ base₂} :
      EPs S tys₁ elems₁ tys₂ elems₂ →
      TR S tys₁ base₁ tys₂ base₂ →
      ER S tys₁ (.FiniteBag elems₁ base₁) tys₂ (.FiniteBag elems₂ base₂)
  | bagAdd_ {S tys₁ tys₂} {bag₁ bag₂ elem₁ elem₂} :
      ER S tys₁ bag₁ tys₂ bag₂ →
      ER S tys₁ elem₁ tys₂ elem₂ →
      ER S tys₁ (.BagAdd bag₁ elem₁) tys₂ (.BagAdd bag₂ elem₂)
  | multiplicityInBag_ {S tys₁ tys₂} {elem₁ elem₂ bag₁ bag₂} :
      ER S tys₁ elem₁ tys₂ elem₂ →
      ER S tys₁ bag₁ tys₂ bag₂ →
      ER S tys₁ (.MultiplicityInBag elem₁ bag₁) tys₂ (.MultiplicityInBag elem₂ bag₂)
  | bagIntersection_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BagIntersection lhs₁ rhs₁) tys₂ (.BagIntersection lhs₂ rhs₂)
  | bagUnion_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BagUnion lhs₁ rhs₁) tys₂ (.BagUnion lhs₂ rhs₂)
  | bagDifference_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.BagDifference lhs₁ rhs₁) tys₂ (.BagDifference lhs₂ rhs₂)
  | finiteMap_ {S tys₁ tys₂} {pairs₁ pairs₂ default₁ default₂ keys₁ keys₂ values₁ values₂} :
      EPs S tys₁ pairs₁ tys₂ pairs₂ →
      ER S tys₁ default₁ tys₂ default₂ →
      TR S tys₁ keys₁ tys₂ keys₂ →
      TR S tys₁ values₁ tys₂ values₂ →
      ER S tys₁ (.FiniteMap pairs₁ default₁ keys₁ values₁) tys₂
        (.FiniteMap pairs₂ default₂ keys₂ values₂)
  | mapApply_ {S tys₁ tys₂} {map₁ map₂ key₁ key₂} :
      ER S tys₁ map₁ tys₂ map₂ →
      ER S tys₁ key₁ tys₂ key₂ →
      ER S tys₁ (.MapApply map₁ key₁) tys₂ (.MapApply map₂ key₂)
  | mapUpdated_ {S tys₁ tys₂} {map₁ map₂ key₁ key₂ value₁ value₂} :
      ER S tys₁ map₁ tys₂ map₂ →
      ER S tys₁ key₁ tys₂ key₂ →
      ER S tys₁ value₁ tys₂ value₂ →
      ER S tys₁ (.MapUpdated map₁ key₁ value₁) tys₂ (.MapUpdated map₂ key₂ value₂)
  | mapMerge_ {S tys₁ tys₂} {mask₁ mask₂ map1₁ map1₂ map2₁ map2₂} :
      ER S tys₁ mask₁ tys₂ mask₂ →
      ER S tys₁ map1₁ tys₂ map1₂ →
      ER S tys₁ map2₁ tys₂ map2₂ →
      ER S tys₁ (.MapMerge mask₁ map1₁ map2₁) tys₂ (.MapMerge mask₂ map1₂ map2₂)
  | propAnd_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.PropAnd exprs₁) tys₂ (.PropAnd exprs₂)
  | propOr_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.PropOr exprs₁) tys₂ (.PropOr exprs₂)
  | propImplies_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.PropImplies lhs₁ rhs₁) tys₂ (.PropImplies lhs₂ rhs₂)
  | propNot_ {S tys₁ tys₂} {expr₁ expr₂} :
      ER S tys₁ expr₁ tys₂ expr₂ →
      ER S tys₁ (.PropNot expr₁) tys₂ (.PropNot expr₂)
  | propEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.PropEquals lhs₁ rhs₁) tys₂ (.PropEquals lhs₂ rhs₂)
  | propIf_ {S tys₁ tys₂} {cond₁ cond₂ thenn₁ thenn₂ elze₁ elze₂} :
      ER S tys₁ cond₁ tys₂ cond₂ →
      ER S tys₁ thenn₁ tys₂ thenn₂ →
      ER S tys₁ elze₁ tys₂ elze₂ →
      ER S tys₁ (.PropIf cond₁ thenn₁ elze₁) tys₂ (.PropIf cond₂ thenn₂ elze₂)
  | propAssume_ {S tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER S tys₁ pred₁ tys₂ pred₂ →
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.PropAssume pred₁ body₁) tys₂ (.PropAssume pred₂ body₂)
  | extEquals_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.ExtEquals lhs₁ rhs₁) tys₂ (.ExtEquals lhs₂ rhs₂)
  | extElementOfSet_ {S tys₁ tys₂} {elem₁ elem₂ set₁ set₂} :
      ER S tys₁ elem₁ tys₂ elem₂ →
      ER S tys₁ set₁ tys₂ set₂ →
      ER S tys₁ (.ExtElementOfSet elem₁ set₁) tys₂ (.ExtElementOfSet elem₂ set₂)
  | extSubsetOf_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.ExtSubsetOf lhs₁ rhs₁) tys₂ (.ExtSubsetOf lhs₂ rhs₂)
  | noTree_ {S tys₁ tys₂} :
      ER S tys₁ .NoTree tys₂ .NoTree
  | choose_ {S tys₁ tys₂} {res tps₁ tps₂ args₁ args₂ tpe₁ tpe₂ pred₁ pred₂} :
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      TR S tys₁ tpe₁ tys₂ tpe₂ →
      ER (S.bind res) tys₁ pred₁ tys₂ pred₂ →
      ER S tys₁ (.Choose res tps₁ args₁ tpe₁ pred₁) tys₂ (.Choose res tps₂ args₂ tpe₂ pred₂)
  | require_ {S tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER S tys₁ pred₁ tys₂ pred₂ →
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Require pred₁ body₁) tys₂ (.Require pred₂ body₂)
  | annotated_ {S tys₁ tys₂} {body₁ body₂} :
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Annotated body₁) tys₂ (.Annotated body₂)
  | ensuring_ {S tys₁ tys₂} {body₁ body₂ res post₁ post₂} :
      ER S tys₁ body₁ tys₂ body₂ →
      ER (S.bind res) tys₁ post₁ tys₂ post₂ →
      ER S tys₁ (.Ensuring body₁ res post₁) tys₂ (.Ensuring body₂ res post₂)
  | assert_ {S tys₁ tys₂} {pred₁ pred₂ body₁ body₂} :
      ER S tys₁ pred₁ tys₂ pred₂ →
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Assert pred₁ body₁) tys₂ (.Assert pred₂ body₂)
  | matchExpr_ {S tys₁ tys₂} {scrutinee₁ scrutinee₂ cases₁ cases₂} :
      ER S tys₁ scrutinee₁ tys₂ scrutinee₂ →
      MCs S tys₁ cases₁ tys₂ cases₂ →
      ER S tys₁ (.MatchExpr scrutinee₁ cases₁) tys₂ (.MatchExpr scrutinee₂ cases₂)
  | passes_ {S tys₁ tys₂} {in_₁ in_₂ out₁ out₂ cases₁ cases₂} :
      ER S tys₁ in_₁ tys₂ in_₂ →
      ER S tys₁ out₁ tys₂ out₂ →
      MCs S tys₁ cases₁ tys₂ cases₂ →
      ER S tys₁ (.Passes in_₁ out₁ cases₁) tys₂ (.Passes in_₂ out₂ cases₂)
  | jVMDivision_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.JVMDivision lhs₁ rhs₁) tys₂ (.JVMDivision lhs₂ rhs₂)
  | jVMRemainder_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.JVMRemainder lhs₁ rhs₁) tys₂ (.JVMRemainder lhs₂ rhs₂)
  | jVMShiftLeft_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.JVMShiftLeft lhs₁ rhs₁) tys₂ (.JVMShiftLeft lhs₂ rhs₂)
  | jVMAShiftRight_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.JVMAShiftRight lhs₁ rhs₁) tys₂ (.JVMAShiftRight lhs₂ rhs₂)
  | jVMLShiftRight_ {S tys₁ tys₂} {lhs₁ lhs₂ rhs₁ rhs₂} :
      ER S tys₁ lhs₁ tys₂ lhs₂ →
      ER S tys₁ rhs₁ tys₂ rhs₂ →
      ER S tys₁ (.JVMLShiftRight lhs₁ rhs₁) tys₂ (.JVMLShiftRight lhs₂ rhs₂)
  | finiteArray_ {S tys₁ tys₂} {elems₁ elems₂} :
      ERs S tys₁ elems₁ tys₂ elems₂ →
      ER S tys₁ (.FiniteArray elems₁) tys₂ (.FiniteArray elems₂)
  | largeArray_ {S tys₁ tys₂} {elems₁ elems₂ default₁ default₂ size₁ size₂} :
      AEs S tys₁ elems₁ tys₂ elems₂ →
      ER S tys₁ default₁ tys₂ default₂ →
      ER S tys₁ size₁ tys₂ size₂ →
      ER S tys₁ (.LargeArray elems₁ default₁ size₁) tys₂ (.LargeArray elems₂ default₂ size₂)
  | arraySelect_ {S tys₁ tys₂} {array₁ array₂ index₁ index₂} :
      ER S tys₁ array₁ tys₂ array₂ →
      ER S tys₁ index₁ tys₂ index₂ →
      ER S tys₁ (.ArraySelect array₁ index₁) tys₂ (.ArraySelect array₂ index₂)
  | arrayUpdated_ {S tys₁ tys₂} {array₁ array₂ index₁ index₂ value₁ value₂} :
      ER S tys₁ array₁ tys₂ array₂ →
      ER S tys₁ index₁ tys₂ index₂ →
      ER S tys₁ value₁ tys₂ value₂ →
      ER S tys₁ (.ArrayUpdated array₁ index₁ value₁) tys₂ (.ArrayUpdated array₂ index₂ value₂)
  | arrayLength_ {S tys₁ tys₂} {array₁ array₂} :
      ER S tys₁ array₁ tys₂ array₂ →
      ER S tys₁ (.ArrayLength array₁) tys₂ (.ArrayLength array₂)
  | decreases_ {S tys₁ tys₂} {body₁ body₂} :
      ER S tys₁ body₁ tys₂ body₂ →
      ER S tys₁ (.Decreases body₁) tys₂ (.Decreases body₂)
  | max_ {S tys₁ tys₂} {exprs₁ exprs₂} :
      ERs S tys₁ exprs₁ tys₂ exprs₂ →
      ER S tys₁ (.Max exprs₁) tys₂ (.Max exprs₂)
  | sizedADT_ {S tys₁ tys₂} {id tps₁ tps₂ args₁ args₂ size₁ size₂} :
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      ERs S tys₁ args₁ tys₂ args₂ →
      ER S tys₁ size₁ tys₂ size₂ →
      ER S tys₁ (.SizedADT id tps₁ args₁ size₁) tys₂ (.SizedADT id tps₂ args₂ size₂)
inductive ERs :
    Scope → List TypeBinding → List Expr → List TypeBinding → List Expr → Prop
  | nil {S tys₁ tys₂} : ERs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ e f es fs} : ER S tys₁ e tys₂ f → ERs S tys₁ es tys₂ fs →
      ERs S tys₁ (e :: es) tys₂ (f :: fs)
inductive OE :
    Scope → List TypeBinding → Option Expr → List TypeBinding → Option Expr → Prop
  | none {S tys₁ tys₂} : OE S tys₁ none tys₂ none
  | some {S tys₁ tys₂ e f} : ER S tys₁ e tys₂ f → OE S tys₁ (some e) tys₂ (some f)
inductive EPs :
    Scope → List TypeBinding → List ExprPair → List TypeBinding → List ExprPair → Prop
  | nil {S tys₁ tys₂} : EPs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ a b c d es fs} : ER S tys₁ a tys₂ c → ER S tys₁ b tys₂ d →
      EPs S tys₁ es tys₂ fs → EPs S tys₁ (.ExprPair a b :: es) tys₂ (.ExprPair c d :: fs)
inductive AEs :
    Scope → List TypeBinding → List ArrayEntry → List TypeBinding → List ArrayEntry → Prop
  | nil {S tys₁ tys₂} : AEs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ i a b es fs} : ER S tys₁ a tys₂ b → AEs S tys₁ es tys₂ fs →
      AEs S tys₁ (.ArrayEntry i a :: es) tys₂ (.ArrayEntry i b :: fs)
inductive MCs :
    Scope → List TypeBinding → List MatchCase → List TypeBinding → List MatchCase → Prop
  | nil {S tys₁ tys₂} : MCs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ p q g h a b cs ds} : PT S tys₁ p tys₂ q →
      OE (S.binds (pbinders p)) tys₁ g tys₂ h → ER (S.binds (pbinders p)) tys₁ a tys₂ b →
      MCs S tys₁ cs tys₂ ds →
      MCs S tys₁ (.MatchCase p g a :: cs) tys₂ (.MatchCase q h b :: ds)
inductive PT :
    Scope → List TypeBinding → Pattern → List TypeBinding → Pattern → Prop
  | wildcardPattern_ {S tys₁ tys₂} {binder} :
      PT S tys₁ (.WildcardPattern binder) tys₂ (.WildcardPattern binder)
  | aDTPattern_ {S tys₁ tys₂} {binder id subs₁ subs₂} :
      PTs S tys₁ subs₁ tys₂ subs₂ →
      PT S tys₁ (.ADTPattern binder id subs₁) tys₂ (.ADTPattern binder id subs₂)
  | tuplePattern_ {S tys₁ tys₂} {binder subs₁ subs₂} :
      PTs S tys₁ subs₁ tys₂ subs₂ →
      PT S tys₁ (.TuplePattern binder subs₁) tys₂ (.TuplePattern binder subs₂)
  | literalPattern_ {S tys₁ tys₂} {binder lit₁ lit₂} :
      ER S tys₁ lit₁ tys₂ lit₂ →
      PT S tys₁ (.LiteralPattern binder lit₁) tys₂ (.LiteralPattern binder lit₂)
  | alternativePattern_ {S tys₁ tys₂} {binder subs₁ subs₂} :
      PTs S tys₁ subs₁ tys₂ subs₂ →
      PT S tys₁ (.AlternativePattern binder subs₁) tys₂ (.AlternativePattern binder subs₂)
  | refinementPattern_ {S tys₁ tys₂} {underlying₁ underlying₂ param pred₁ pred₂} :
      PT S tys₁ underlying₁ tys₂ underlying₂ →
      ER (S.bind param) tys₁ pred₁ tys₂ pred₂ →
      PT S tys₁ (.RefinementPattern underlying₁ param pred₁) tys₂
        (.RefinementPattern underlying₂ param pred₂)
  | unapplyPattern_ {S tys₁ tys₂} {binder recs₁ recs₂ id tps₁ tps₂ is_empty is_empty_tps₁ is_empty_tps₂ get get_tps₁ get_tps₂ subs₁ subs₂} :
      ERs S tys₁ recs₁ tys₂ recs₂ →
      TRs Scope.all tys₁ tps₁ tys₂ tps₂ →
      TRs Scope.all tys₁ is_empty_tps₁ tys₂ is_empty_tps₂ →
      TRs Scope.all tys₁ get_tps₁ tys₂ get_tps₂ →
      PTs S tys₁ subs₁ tys₂ subs₂ →
      PT S tys₁ (.UnapplyPattern binder recs₁ id tps₁ is_empty is_empty_tps₁ get get_tps₁ subs₁) tys₂
        (.UnapplyPattern binder recs₂ id tps₂ is_empty is_empty_tps₂ get get_tps₂ subs₂)
inductive PTs :
    Scope → List TypeBinding → List Pattern → List TypeBinding → List Pattern → Prop
  | nil {S tys₁ tys₂} : PTs S tys₁ [] tys₂ []
  | cons {S tys₁ tys₂ p q ps qs} : PT S tys₁ p tys₂ q → PTs S tys₁ ps tys₂ qs →
      PTs S tys₁ (p :: ps) tys₂ (q :: qs)
end

end Stainless.Instance
