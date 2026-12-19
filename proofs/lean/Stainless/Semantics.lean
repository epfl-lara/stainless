/- Copyright 2009-2026 EPFL, Lausanne -/

-- Generated from semantics.md by inox.semantics.Codegen. Do not edit: change semantics.md
-- and regenerate (see proofs/README.md).

set_option autoImplicit false
set_option linter.unusedVariables false

set_option maxHeartbeats 1000000

namespace Stainless.Semantics

/-- The names of variables, functions, constructors, sorts and fields. -/
abbrev Id := String

inductive Result (T : Type) : Type where
  | Ok (value : T) : Result T
  | Stuck : Result T
  | OutOfFuel : Result T

inductive RoundingMode : Type where
  | RNE : RoundingMode
  | RNA : RoundingMode
  | RTP : RoundingMode
  | RTN : RoundingMode
  | RTZ : RoundingMode

mutual
inductive Ty : Type where
  | IntegerType : Ty
  | BooleanType : Ty
  | UnitType : Ty
  | CharType : Ty
  | RealType : Ty
  | StringType : Ty
  | BVType (signed : Bool) (width : Int) : Ty
  | FPType (exponent : Int) (significand : Int) : Ty
  | RoundingModeType : Ty
  | TypeParameter (id : Id) : Ty
  | TupleType (elems : List Ty) : Ty
  | SetType (elem : Ty) : Ty
  | BagType (elem : Ty) : Ty
  | MapType (from_ : Ty) (to : Ty) : Ty
  | FunctionType (from_ : List Ty) (to : Ty) : Ty
  | ADTType (sort : Id) (args : List Ty) : Ty
  | RefinementType (id : Id) (base : Ty) (prop : Expr) : Ty
  | PropType : Ty
  | PiType (params : List Param) (to : Ty) : Ty
  | SigmaType (params : List Param) (to : Ty) : Ty
  | ArrayType (base : Ty) : Ty

inductive Param : Type where
  | Param (id : Id) (tpe : Ty) : Param

inductive Expr : Type where
  | Assume (pred : Expr) (body : Expr) : Expr
  | Variable (id : Id) : Expr
  | Let (id : Id) (value : Expr) (body : Expr) : Expr
  | Application (callee : Expr) (args : List Expr) : Expr
  | Lambda (params : List Param) (body : Expr) : Expr
  | Forall (params : List Param) (body : Expr) : Expr
  | UninterpretedCall (id : Id) (tps : List Ty) (args : List Expr) : Expr
  | Error : Expr
  | FunctionInvocation (id : Id) (tps : List Ty) (args : List Expr) : Expr
  | IfExpr (cond : Expr) (thenn : Expr) (elze : Expr) : Expr
  | CharLiteral (code : Int) : Expr
  | BVLiteral (signed : Bool) (width : Int) (bits : Int) : Expr
  | IntegerLiteral (value : Int) : Expr
  | FractionLiteral (num : Int) (den : Int) : Expr
  | FPLiteral (exponent : Int) (significand : Int) (bits : Int) : Expr
  | BooleanLiteral (value : Bool) : Expr
  | StringLiteral (chars : List Int) : Expr
  | UnitLiteral : Expr
  | RoundNearestTiesToEven : Expr
  | RoundNearestTiesToAway : Expr
  | RoundTowardPositive : Expr
  | RoundTowardNegative : Expr
  | RoundTowardZero : Expr
  | ADT (id : Id) (tps : List Ty) (args : List Expr) : Expr
  | IsConstructor (expr : Expr) (id : Id) : Expr
  | ADTSelector (adt : Expr) (selector : Id) : Expr
  | Equals (lhs : Expr) (rhs : Expr) : Expr
  | And (exprs : List Expr) : Expr
  | Or (exprs : List Expr) : Expr
  | Implies (lhs : Expr) (rhs : Expr) : Expr
  | Not (expr : Expr) : Expr
  | StringConcat (lhs : Expr) (rhs : Expr) : Expr
  | SubString (expr : Expr) (start : Expr) (end_ : Expr) : Expr
  | StringLength (expr : Expr) : Expr
  | Plus (lhs : Expr) (rhs : Expr) : Expr
  | Minus (lhs : Expr) (rhs : Expr) : Expr
  | UMinus (expr : Expr) : Expr
  | Times (lhs : Expr) (rhs : Expr) : Expr
  | Division (lhs : Expr) (rhs : Expr) : Expr
  | Remainder (lhs : Expr) (rhs : Expr) : Expr
  | Modulo (lhs : Expr) (rhs : Expr) : Expr
  | LessThan (lhs : Expr) (rhs : Expr) : Expr
  | GreaterThan (lhs : Expr) (rhs : Expr) : Expr
  | LessEquals (lhs : Expr) (rhs : Expr) : Expr
  | GreaterEquals (lhs : Expr) (rhs : Expr) : Expr
  | BVNot (expr : Expr) : Expr
  | BVAnd (lhs : Expr) (rhs : Expr) : Expr
  | BVOr (lhs : Expr) (rhs : Expr) : Expr
  | BVXor (lhs : Expr) (rhs : Expr) : Expr
  | BVShiftLeft (lhs : Expr) (rhs : Expr) : Expr
  | BVAShiftRight (lhs : Expr) (rhs : Expr) : Expr
  | BVLShiftRight (lhs : Expr) (rhs : Expr) : Expr
  | BVNarrowingCast (expr : Expr) (width : Int) : Expr
  | BVWideningCast (expr : Expr) (width : Int) : Expr
  | BVUnsignedToSigned (expr : Expr) : Expr
  | BVSignedToUnsigned (expr : Expr) : Expr
  | BVToInt (expr : Expr) : Expr
  | IntToBV (width : Int) (signed : Bool) (expr : Expr) : Expr
  | FPEquals (lhs : Expr) (rhs : Expr) : Expr
  | FPAdd (rm : Expr) (lhs : Expr) (rhs : Expr) : Expr
  | FPSub (rm : Expr) (lhs : Expr) (rhs : Expr) : Expr
  | FPUMinus (expr : Expr) : Expr
  | FPFMA (rm : Expr) (e1 : Expr) (e2 : Expr) (e3 : Expr) : Expr
  | FPMul (rm : Expr) (lhs : Expr) (rhs : Expr) : Expr
  | FPDiv (rm : Expr) (lhs : Expr) (rhs : Expr) : Expr
  | FPAbs (expr : Expr) : Expr
  | FPMax (lhs : Expr) (rhs : Expr) : Expr
  | FPMin (lhs : Expr) (rhs : Expr) : Expr
  | FPRound (rm : Expr) (expr : Expr) : Expr
  | Sqrt (rm : Expr) (expr : Expr) : Expr
  | FPCast (exponent : Int) (significand : Int) (rm : Expr) (expr : Expr) : Expr
  | FPFromBinary (exponent : Int) (significand : Int) (expr : Expr) : Expr
  | FPToBV (width : Int) (signed : Bool) (rm : Expr) (expr : Expr) : Expr
  | FPToReal (expr : Expr) : Expr
  | FPLessThan (lhs : Expr) (rhs : Expr) : Expr
  | FPGreaterThan (lhs : Expr) (rhs : Expr) : Expr
  | FPLessEquals (lhs : Expr) (rhs : Expr) : Expr
  | FPGreaterEquals (lhs : Expr) (rhs : Expr) : Expr
  | FPIsZero (expr : Expr) : Expr
  | FPIsInfinite (expr : Expr) : Expr
  | FPIsNaN (expr : Expr) : Expr
  | FPIsNegative (expr : Expr) : Expr
  | FPIsPositive (expr : Expr) : Expr
  | FPIsNormal (expr : Expr) : Expr
  | FPIsSubnormal (expr : Expr) : Expr
  | Tuple (exprs : List Expr) : Expr
  | TupleSelect (tuple : Expr) (index : Int) : Expr
  | FiniteSet (elems : List Expr) (base : Ty) : Expr
  | SetAdd (set : Expr) (elem : Expr) : Expr
  | ElementOfSet (elem : Expr) (set : Expr) : Expr
  | SubsetOf (lhs : Expr) (rhs : Expr) : Expr
  | SetIntersection (lhs : Expr) (rhs : Expr) : Expr
  | SetUnion (lhs : Expr) (rhs : Expr) : Expr
  | SetDifference (lhs : Expr) (rhs : Expr) : Expr
  | FiniteBag (elems : List ExprPair) (base : Ty) : Expr
  | BagAdd (bag : Expr) (elem : Expr) : Expr
  | MultiplicityInBag (elem : Expr) (bag : Expr) : Expr
  | BagIntersection (lhs : Expr) (rhs : Expr) : Expr
  | BagUnion (lhs : Expr) (rhs : Expr) : Expr
  | BagDifference (lhs : Expr) (rhs : Expr) : Expr
  | FiniteMap (pairs : List ExprPair) (default : Expr) (keys : Ty) (values : Ty) : Expr
  | MapApply (map : Expr) (key : Expr) : Expr
  | MapUpdated (map : Expr) (key : Expr) (value : Expr) : Expr
  | MapMerge (mask : Expr) (map1 : Expr) (map2 : Expr) : Expr
  | PropAnd (exprs : List Expr) : Expr
  | PropOr (exprs : List Expr) : Expr
  | PropImplies (lhs : Expr) (rhs : Expr) : Expr
  | PropNot (expr : Expr) : Expr
  | PropEquals (lhs : Expr) (rhs : Expr) : Expr
  | PropIf (cond : Expr) (thenn : Expr) (elze : Expr) : Expr
  | PropAssume (pred : Expr) (body : Expr) : Expr
  | ExtEquals (lhs : Expr) (rhs : Expr) : Expr
  | ExtElementOfSet (elem : Expr) (set : Expr) : Expr
  | ExtSubsetOf (lhs : Expr) (rhs : Expr) : Expr
  | NoTree : Expr
  | Choose (res : Id) (tps : List Ty) (args : List Expr) (tpe : Ty) (pred : Expr) : Expr
  | Require (pred : Expr) (body : Expr) : Expr
  | Annotated (body : Expr) : Expr
  | Ensuring (body : Expr) (res : Id) (post : Expr) : Expr
  | Assert (pred : Expr) (body : Expr) : Expr
  | MatchExpr (scrutinee : Expr) (cases : List MatchCase) : Expr
  | Passes (in_ : Expr) (out : Expr) (cases : List MatchCase) : Expr
  | JVMDivision (lhs : Expr) (rhs : Expr) : Expr
  | JVMRemainder (lhs : Expr) (rhs : Expr) : Expr
  | JVMShiftLeft (lhs : Expr) (rhs : Expr) : Expr
  | JVMAShiftRight (lhs : Expr) (rhs : Expr) : Expr
  | JVMLShiftRight (lhs : Expr) (rhs : Expr) : Expr
  | FiniteArray (elems : List Expr) : Expr
  | LargeArray (elems : List ArrayEntry) (default : Expr) (size : Expr) : Expr
  | ArraySelect (array : Expr) (index : Expr) : Expr
  | ArrayUpdated (array : Expr) (index : Expr) (value : Expr) : Expr
  | ArrayLength (array : Expr) : Expr
  | Decreases (body : Expr) : Expr
  | Max (exprs : List Expr) : Expr
  | SizedADT (id : Id) (tps : List Ty) (args : List Expr) (size : Expr) : Expr

inductive ExprPair : Type where
  | ExprPair (fst : Expr) (snd : Expr) : ExprPair

inductive ArrayEntry : Type where
  | ArrayEntry (index : Int) (value : Expr) : ArrayEntry

inductive MatchCase : Type where
  | MatchCase (pattern : Pattern) (guard : Option Expr) (rhs : Expr) : MatchCase

inductive Pattern : Type where
  | WildcardPattern (binder : Option Id) : Pattern
  | ADTPattern (binder : Option Id) (id : Id) (subs : List Pattern) : Pattern
  | TuplePattern (binder : Option Id) (subs : List Pattern) : Pattern
  | LiteralPattern (binder : Option Id) (lit : Expr) : Pattern
  | AlternativePattern (binder : Option Id) (subs : List Pattern) : Pattern
  | RefinementPattern (underlying : Pattern) (param : Id) (pred : Expr) : Pattern
  | UnapplyPattern (binder : Option Id) (recs : List Expr) (id : Id) (tps : List Ty) (is_empty : Id) (is_empty_tps : List Ty) (get : Id) (get_tps : List Ty) (subs : List Pattern) : Pattern
end

inductive TypeBinding : Type where
  | TypeBinding (id : Id) (tpe : Ty) (env : List TypeBinding) : TypeBinding

mutual
inductive Value : Type where
  | IntV (value : Int) : Value
  | BoolV (value : Bool) : Value
  | UnitV : Value
  | CharV (code : Int) : Value
  | RealV (num : Int) (den : Int) : Value
  | StringV (chars : List Int) : Value
  | BVV (signed : Bool) (width : Int) (bits : Int) : Value
  | FPV (exponent : Int) (significand : Int) (bits : Int) : Value
  | RoundingModeV (mode : RoundingMode) : Value
  | TupleV (elems : List Value) : Value
  | ClosureV (params : List Param) (body : Expr) (env : Env) : Value
  | SetV (base : Ty) (elems : List Value) : Value
  | BagV (base : Ty) (entries : List BagEntry) : Value
  | MapV (keys : Ty) (values : Ty) (entries : List MapEntry) (default : Value) : Value
  | ADTV (ctor : Id) (tps : List Ty) (args : List Value) : Value
  | PropV (term : Expr) (env : Env) : Value
  | ArrayV (elems : List Value) : Value

inductive BagEntry : Type where
  | BagEntry (elem : Value) (count : Int) : BagEntry

inductive MapEntry : Type where
  | MapEntry (key : Value) (value : Value) : MapEntry

inductive Binding : Type where
  | Binding (id : Id) (value : Value) : Binding

inductive Env : Type where
  | Env (types : List TypeBinding) (vars : List Binding) : Env
end

inductive FunDef : Type where
  | FunDef (id : Id) (tparams : List Id) (params : List Id) (ptypes : List Ty) (result : Ty) (body : Expr) : FunDef

inductive Constructor : Type where
  | Constructor (id : Id) (sort : Id) (fields : List Param) : Constructor

inductive ADTSort : Type where
  | Sort (id : Id) (tparams : List Id) (invariant : Option Id) (equality : Option Id) : ADTSort

inductive Interpretation : Type where
  | Interpretation (id : Id) (tps : List Ty) (params : List Id) (body : Expr) : Interpretation

inductive FunctionEquality : Type where
  | NoFunctionEquality : FunctionEquality
  | ExtensionalEquality : FunctionEquality

inductive FunctionTypes : Type where
  | PartialFunctions : FunctionTypes
  | TotalFunctions : FunctionTypes

inductive Program : Type where
  | Program (functions : List FunDef) (constructors : List Constructor) (sorts : List ADTSort) (interpretations : List Interpretation) (equality : FunctionEquality) (function_types : FunctionTypes) : Program

inductive BitOp : Type where
  | AndOp : BitOp
  | OrOp : BitOp
  | XorOp : BitOp
  | ShiftLeftOp : BitOp
  | AShiftRightOp : BitOp
  | LShiftRightOp : BitOp

inductive Rat : Type where
  | Rat (num : Int) (den : Int) : Rat

inductive FPOp : Type where
  | FPAddOp : FPOp
  | FPSubOp : FPOp
  | FPMulOp : FPOp
  | FPDivOp : FPOp
  | FPMinOp : FPOp
  | FPMaxOp : FPOp

inductive FPRel : Type where
  | FPEqRel : FPRel
  | FPLtRel : FPRel
  | FPLeRel : FPRel

inductive FPClass : Type where
  | ZeroClass : FPClass
  | InfiniteClass : FPClass
  | NaNClass : FPClass
  | NegativeClass : FPClass
  | PositiveClass : FPClass
  | NormalClass : FPClass
  | SubnormalClass : FPClass

inductive BagOp : Type where
  | IntersectionOp : BagOp
  | UnionOp : BagOp
  | DifferenceOp : BagOp

inductive Instance : Type where
  | Instance (id : Id) (tps : List Ty) (params : List Ty) (result : Ty) : Instance

inductive IdPair : Type where
  | IdPair (fst : Id) (snd : Id) : IdPair

inductive ArrayEntryValue : Type where
  | ArrayEntryValue (index : Int) (value : Value) : ArrayEntryValue

/-- Proves that a call of a function that matches types decreases its measure. -/
macro "pair_lt" : tactic => `(tactic| first | omega | (simp; done) | (simp; omega))

macro "pair_decreasing" : tactic => `(tactic| first
  | (apply Prod.Lex.right; apply Prod.Lex.right; decide)
  | (apply Prod.Lex.right; apply Prod.Lex.left; pair_lt)
  | (apply Prod.Lex.left; pair_lt))

noncomputable section

open Classical

/-- A question of types or truth that the oracle answers, with its arguments. -/
inductive Question : Type where
  | has_type (P : Program) (env : Env) (v : Value) (t : Ty) : Question
  | holds (P : Program) (env : Env) (prop : Expr) : Question
  | invariant_holds (P : Program) (f : Id) (args : List Ty) (tenv : List TypeBinding) (v : Value) : Question
  | function_has_type (P : Program) (env : Env) (f : Value) (from_ : List Ty) (to : Ty) : Question
  | pi_has_type (P : Program) (env : Env) (f : Value) (ps : List Param) (to : Ty) : Question
  | function_terminates (P : Program) (env : Env) (f : Value) (from_ : List Ty) : Question
  | pi_terminates (P : Program) (env : Env) (f : Value) (ps : List Param) : Question
  | sigma_has_type (P : Program) (env : Env) (vs : List Value) (ps : List Param) (to : Ty) : Question
  | have_types (P : Program) (env : Env) (vs : List Value) (ts : List Ty) : Question
  | params_have_types (P : Program) (env : Env) (vs : List Value) (ps : List Param) : Question
  | all_have_type (P : Program) (env : Env) (vs : List Value) (t : Ty) : Question
  | bag_has_type (P : Program) (env : Env) (xs : List BagEntry) (t : Ty) : Question
  | map_has_type (P : Program) (env : Env) (xs : List MapEntry) (t : Ty) (u : Ty) : Question
  | has_shape (P : Program) (env : Env) (v : Value) (t : Ty) : Question
  | function_has_shape (P : Program) (env : Env) (f : Value) (from_ : List Ty) (to : Ty) : Question
  | have_shapes (P : Program) (env : Env) (vs : List Value) (ts : List Ty) : Question
  | all_have_shape (P : Program) (env : Env) (vs : List Value) (t : Ty) : Question
  | bag_has_shape (P : Program) (env : Env) (xs : List BagEntry) (t : Ty) : Question
  | map_has_shape (P : Program) (env : Env) (xs : List MapEntry) (t : Ty) (u : Ty) : Question
  | assumption_holds (P : Program) (env : Env) (prop : Expr) : Question
  | assumption_fails (P : Program) (env : Env) (prop : Expr) : Question
  | prop_holds (P : Program) (env : Env) (t : Expr) : Question
  | prop_fails (P : Program) (env : Env) (t : Expr) : Question
  | fails (P : Program) (env : Env) (prop : Expr) : Question
  | ext_equal (P : Program) (a : Value) (b : Value) : Question

/-- The functions of the semantics that quantify over values and are defined in terms of
themselves, through the evaluation of the functions that values hold. Such a definition is no
recursion that Lean accepts, so the semantics is relative to an oracle that gives them, and
`Oracle.Sound` states that the oracle gives them as the semantics defines them. -/
structure Oracle : Type where
  value_eq : Program → Int → Value → Value → (Result Bool)
  values_eq : Program → Int → (List Value) → (List Value) → (Result Bool)
  set_contains : Program → Int → (List Value) → Value → (Result Bool)
  subset : Program → Int → (List Value) → (List Value) → (Result Bool)
  bag_get : Program → Int → (List BagEntry) → Value → (Result Int)
  sub_bag : Program → Int → (List BagEntry) → (List BagEntry) → (Result Bool)
  map_get : Program → Int → (List MapEntry) → Value → Value → (Result Value)
  same_entries : Program → Int → (List MapEntry) → (List MapEntry) → Value → (List MapEntry) → Value → (Result Bool)
  resolve : (List TypeBinding) → Ty → Ty
  resolve_params : (List TypeBinding) → (List Param) → (List Param)
  resolve_all : (List TypeBinding) → (List Ty) → (List Ty)
  has_type : Program → Env → Value → Ty → Bool
  holds : Program → Env → Expr → Bool
  invariant_holds : Program → Id → (List Ty) → (List TypeBinding) → Value → Bool
  function_has_type : Program → Env → Value → (List Ty) → Ty → Bool
  pi_has_type : Program → Env → Value → (List Param) → Ty → Bool
  function_terminates : Program → Env → Value → (List Ty) → Bool
  pi_terminates : Program → Env → Value → (List Param) → Bool
  sigma_has_type : Program → Env → (List Value) → (List Param) → Ty → Bool
  have_types : Program → Env → (List Value) → (List Ty) → Bool
  params_have_types : Program → Env → (List Value) → (List Param) → Bool
  all_have_type : Program → Env → (List Value) → Ty → Bool
  bag_has_type : Program → Env → (List BagEntry) → Ty → Bool
  map_has_type : Program → Env → (List MapEntry) → Ty → Ty → Bool
  has_shape : Program → Env → Value → Ty → Bool
  function_has_shape : Program → Env → Value → (List Ty) → Ty → Bool
  have_shapes : Program → Env → (List Value) → (List Ty) → Bool
  all_have_shape : Program → Env → (List Value) → Ty → Bool
  bag_has_shape : Program → Env → (List BagEntry) → Ty → Bool
  map_has_shape : Program → Env → (List MapEntry) → Ty → Ty → Bool
  assumption_holds : Program → Env → Expr → Bool
  assumption_fails : Program → Env → Expr → Bool
  prop_holds : Program → Env → Expr → Bool
  prop_fails : Program → Env → Expr → Bool
  fails : Program → Env → Expr → Bool
  ext_equal : Program → Value → Value → Bool
  admits : Program → Ty → Value → Bool

def lookup_var (vars : List Binding) (x : Id) : Result Value :=
  (match vars with
  | List.nil =>
    Result.Stuck
  | (List.cons (Binding.Binding y v) rest) =>
    (if _h : x = y then
      (Result.Ok v)
    else
      (lookup_var rest x)))

def lookup_type (types : List TypeBinding) (x : Id) : Option TypeBinding :=
  (match types with
  | List.nil =>
    Option.none
  | (List.cons b rest) =>
    (match b with
    | (TypeBinding.TypeBinding y _ _) =>
      (if _h : x = y then
        (Option.some b)
      else
        (lookup_type rest x))))

def bind_types (ids : List Id) (tps : List Ty) (env : List TypeBinding) : List TypeBinding :=
  (match ids with
  | List.nil =>
    List.nil
  | (List.cons x xs) =>
    (match tps with
    | List.nil =>
      List.nil
    | (List.cons t ts) =>
      (List.cons (TypeBinding.TypeBinding x t env) (bind_types xs ts env))))

def env_types (env : Env) : List TypeBinding :=
  (match env with
  | (Env.Env tys _) =>
    tys)

def env_vars (env : Env) : List Binding :=
  (match env with
  | (Env.Env _ vars) =>
    vars)

def env_bind (env : Env) (x : Id) (v : Value) : Env :=
  (match env with
  | (Env.Env tys vars) =>
    (Env.Env tys (List.cons (Binding.Binding x v) vars)))

def param_ids (ps : List Param) : List Id :=
  (match ps with
  | List.nil =>
    List.nil
  | (List.cons (Param.Param x _) rest) =>
    (List.cons x (param_ids rest)))

def bind_all (ids : List Id) (vs : List Value) : Result (List Binding) :=
  (match ids with
  | List.nil =>
    (match vs with
    | List.nil =>
      (Result.Ok List.nil)
    | _ =>
      Result.Stuck)
  | (List.cons x xs) =>
    (match vs with
    | List.nil =>
      Result.Stuck
    | (List.cons v rest) =>
      (match (bind_all xs rest) with
      | Result.Ok bs =>
        (Result.Ok (List.cons (Binding.Binding x v) bs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))

def lookup_fun (fs : List FunDef) (f : Id) : Result FunDef :=
  (match fs with
  | List.nil =>
    Result.Stuck
  | (List.cons fd rest) =>
    (match fd with
    | (FunDef.FunDef g _ _ _ _ _) =>
      (if _h : f = g then
        (Result.Ok fd)
      else
        (lookup_fun rest f))))

def lookup_ctor (cs : List Constructor) (c : Id) : Result Constructor :=
  (match cs with
  | List.nil =>
    Result.Stuck
  | (List.cons k rest) =>
    (match k with
    | (Constructor.Constructor d _ _) =>
      (if _h : c = d then
        (Result.Ok k)
      else
        (lookup_ctor rest c))))

def lookup_sort (ss : List ADTSort) (s : Id) : Result ADTSort :=
  (match ss with
  | List.nil =>
    Result.Stuck
  | (List.cons srt rest) =>
    (match srt with
    | (ADTSort.Sort t _ _ _) =>
      (if _h : s = t then
        (Result.Ok srt)
      else
        (lookup_sort rest s))))

def select_field (fields : List Param) (args : List Value) (sel : Id) : Result Value :=
  (match fields with
  | List.nil =>
    Result.Stuck
  | (List.cons (Param.Param f _) fs) =>
    (match args with
    | List.nil =>
      Result.Stuck
    | (List.cons v vs) =>
      (if _h : f = sel then
        (Result.Ok v)
      else
        (select_field fs vs sel))))

def append_env (bs : List Binding) (env : List Binding) : List Binding :=
  (match bs with
  | List.nil =>
    env
  | (List.cons b rest) =>
    (List.cons b (append_env rest env)))

def insert_binding (b : Binding) (bs : List Binding) : List Binding :=
  (match bs with
  | List.nil =>
    (List.cons b List.nil)
  | (List.cons c rest) =>
    (match b with
    | (Binding.Binding x _) =>
      (match c with
      | (Binding.Binding y _) =>
        (if _h : x < y then
          (List.cons b bs)
        else
          (List.cons c (insert_binding b rest))))))

def sort_bindings (bs : List Binding) : List Binding :=
  (match bs with
  | List.nil =>
    List.nil
  | (List.cons b rest) =>
    (insert_binding b (sort_bindings rest)))

def mem_id (x : Id) (xs : List Id) : Bool :=
  (match xs with
  | List.nil =>
    false
  | (List.cons y rest) =>
    ((decide (x = y)) || (mem_id x rest)))

def binder_ids (b : Option Id) (acc : List Id) : List Id :=
  (match b with
  | Option.none =>
    acc
  | (Option.some y) =>
    (List.cons y acc))

mutual
def pattern_ids (p : Pattern) (acc : List Id) : List Id :=
  (match p with
  | (Pattern.WildcardPattern b) =>
    (binder_ids b acc)
  | (Pattern.ADTPattern b _ subs) =>
    (binder_ids b (patterns_ids subs acc))
  | (Pattern.TuplePattern b subs) =>
    (binder_ids b (patterns_ids subs acc))
  | (Pattern.LiteralPattern b _) =>
    (binder_ids b acc)
  | (Pattern.AlternativePattern b _) =>
    (binder_ids b acc)
  | (Pattern.RefinementPattern under _ _) =>
    (pattern_ids under acc)
  | (Pattern.UnapplyPattern b _ _ _ _ _ _ _ subs) =>
    (binder_ids b (patterns_ids subs acc)))

def patterns_ids (ps : List Pattern) (acc : List Id) : List Id :=
  (match ps with
  | List.nil =>
    acc
  | (List.cons p rest) =>
    (pattern_ids p (patterns_ids rest acc)))
end

mutual
def occurs_free (x : Id) (e : Expr) : Bool :=
  match e with
  | (Expr.Assume pred1 body1) =>
    ((occurs_free x pred1) || (occurs_free x body1))
  | (Expr.Variable id1) =>
    (decide (x = id1))
  | (Expr.Let id1 value1 body1) =>
    ((occurs_free x value1) || ((!(decide (x = id1))) && (occurs_free x body1)))
  | (Expr.Application callee1 args1) =>
    ((occurs_free x callee1) || (occurs_free_exprs x args1))
  | (Expr.Lambda params1 body1) =>
    ((occurs_free_params x params1) || ((!(mem_id x (param_ids params1))) && (occurs_free x body1)))
  | (Expr.Forall params1 body1) =>
    ((occurs_free_params x params1) || ((!(mem_id x (param_ids params1))) && (occurs_free x body1)))
  | (Expr.UninterpretedCall id1 tps1 args1) =>
    ((occurs_free_types x tps1) || (occurs_free_exprs x args1))
  | Expr.Error =>
    false
  | (Expr.FunctionInvocation id1 tps1 args1) =>
    ((occurs_free_types x tps1) || (occurs_free_exprs x args1))
  | (Expr.IfExpr cond1 thenn1 elze1) =>
    ((occurs_free x cond1) || ((occurs_free x thenn1) || (occurs_free x elze1)))
  | (Expr.CharLiteral code1) =>
    false
  | (Expr.BVLiteral signed1 width1 bits1) =>
    false
  | (Expr.IntegerLiteral value1) =>
    false
  | (Expr.FractionLiteral num1 den1) =>
    false
  | (Expr.FPLiteral exponent1 significand1 bits1) =>
    false
  | (Expr.BooleanLiteral value1) =>
    false
  | (Expr.StringLiteral chars1) =>
    false
  | Expr.UnitLiteral =>
    false
  | Expr.RoundNearestTiesToEven =>
    false
  | Expr.RoundNearestTiesToAway =>
    false
  | Expr.RoundTowardPositive =>
    false
  | Expr.RoundTowardNegative =>
    false
  | Expr.RoundTowardZero =>
    false
  | (Expr.ADT id1 tps1 args1) =>
    ((occurs_free_types x tps1) || (occurs_free_exprs x args1))
  | (Expr.IsConstructor expr1 id1) =>
    (occurs_free x expr1)
  | (Expr.ADTSelector adt1 selector1) =>
    (occurs_free x adt1)
  | (Expr.Equals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.And exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.Or exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.Implies lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.Not expr1) =>
    (occurs_free x expr1)
  | (Expr.StringConcat lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.SubString expr1 start1 end1) =>
    ((occurs_free x expr1) || ((occurs_free x start1) || (occurs_free x end1)))
  | (Expr.StringLength expr1) =>
    (occurs_free x expr1)
  | (Expr.Plus lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.Minus lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.UMinus expr1) =>
    (occurs_free x expr1)
  | (Expr.Times lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.Division lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.Remainder lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.Modulo lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.LessThan lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.GreaterThan lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.LessEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.GreaterEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVNot expr1) =>
    (occurs_free x expr1)
  | (Expr.BVAnd lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVOr lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVXor lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVShiftLeft lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVAShiftRight lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVLShiftRight lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BVNarrowingCast expr1 width1) =>
    (occurs_free x expr1)
  | (Expr.BVWideningCast expr1 width1) =>
    (occurs_free x expr1)
  | (Expr.BVUnsignedToSigned expr1) =>
    (occurs_free x expr1)
  | (Expr.BVSignedToUnsigned expr1) =>
    (occurs_free x expr1)
  | (Expr.BVToInt expr1) =>
    (occurs_free x expr1)
  | (Expr.IntToBV width1 signed1 expr1) =>
    (occurs_free x expr1)
  | (Expr.FPEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPAdd rm1 lhs1 rhs1) =>
    ((occurs_free x rm1) || ((occurs_free x lhs1) || (occurs_free x rhs1)))
  | (Expr.FPSub rm1 lhs1 rhs1) =>
    ((occurs_free x rm1) || ((occurs_free x lhs1) || (occurs_free x rhs1)))
  | (Expr.FPUMinus expr1) =>
    (occurs_free x expr1)
  | (Expr.FPFMA rm1 e11 e21 e31) =>
    ((occurs_free x rm1) || ((occurs_free x e11) || ((occurs_free x e21) || (occurs_free x e31))))
  | (Expr.FPMul rm1 lhs1 rhs1) =>
    ((occurs_free x rm1) || ((occurs_free x lhs1) || (occurs_free x rhs1)))
  | (Expr.FPDiv rm1 lhs1 rhs1) =>
    ((occurs_free x rm1) || ((occurs_free x lhs1) || (occurs_free x rhs1)))
  | (Expr.FPAbs expr1) =>
    (occurs_free x expr1)
  | (Expr.FPMax lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPMin lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPRound rm1 expr1) =>
    ((occurs_free x rm1) || (occurs_free x expr1))
  | (Expr.Sqrt rm1 expr1) =>
    ((occurs_free x rm1) || (occurs_free x expr1))
  | (Expr.FPCast exponent1 significand1 rm1 expr1) =>
    ((occurs_free x rm1) || (occurs_free x expr1))
  | (Expr.FPFromBinary exponent1 significand1 expr1) =>
    (occurs_free x expr1)
  | (Expr.FPToBV width1 signed1 rm1 expr1) =>
    ((occurs_free x rm1) || (occurs_free x expr1))
  | (Expr.FPToReal expr1) =>
    (occurs_free x expr1)
  | (Expr.FPLessThan lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPGreaterThan lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPLessEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPGreaterEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FPIsZero expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsInfinite expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsNaN expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsNegative expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsPositive expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsNormal expr1) =>
    (occurs_free x expr1)
  | (Expr.FPIsSubnormal expr1) =>
    (occurs_free x expr1)
  | (Expr.Tuple exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.TupleSelect tuple1 index1) =>
    (occurs_free x tuple1)
  | (Expr.FiniteSet elems1 base1) =>
    ((occurs_free_exprs x elems1) || (occurs_free_type x base1))
  | (Expr.SetAdd set1 elem1) =>
    ((occurs_free x set1) || (occurs_free x elem1))
  | (Expr.ElementOfSet elem1 set1) =>
    ((occurs_free x elem1) || (occurs_free x set1))
  | (Expr.SubsetOf lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.SetIntersection lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.SetUnion lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.SetDifference lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FiniteBag elems1 base1) =>
    ((occurs_free_entries x elems1) || (occurs_free_type x base1))
  | (Expr.BagAdd bag1 elem1) =>
    ((occurs_free x bag1) || (occurs_free x elem1))
  | (Expr.MultiplicityInBag elem1 bag1) =>
    ((occurs_free x elem1) || (occurs_free x bag1))
  | (Expr.BagIntersection lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BagUnion lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.BagDifference lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FiniteMap pairs1 default1 keys1 values1) =>
    ((occurs_free_entries x pairs1) || ((occurs_free x default1) || ((occurs_free_type x keys1) || (occurs_free_type x values1))))
  | (Expr.MapApply map1 key1) =>
    ((occurs_free x map1) || (occurs_free x key1))
  | (Expr.MapUpdated map1 key1 value1) =>
    ((occurs_free x map1) || ((occurs_free x key1) || (occurs_free x value1)))
  | (Expr.MapMerge mask1 map11 map21) =>
    ((occurs_free x mask1) || ((occurs_free x map11) || (occurs_free x map21)))
  | (Expr.PropAnd exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.PropOr exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.PropImplies lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.PropNot expr1) =>
    (occurs_free x expr1)
  | (Expr.PropEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.PropIf cond1 thenn1 elze1) =>
    ((occurs_free x cond1) || ((occurs_free x thenn1) || (occurs_free x elze1)))
  | (Expr.PropAssume pred1 body1) =>
    ((occurs_free x pred1) || (occurs_free x body1))
  | (Expr.ExtEquals lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.ExtElementOfSet elem1 set1) =>
    ((occurs_free x elem1) || (occurs_free x set1))
  | (Expr.ExtSubsetOf lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | Expr.NoTree =>
    false
  | (Expr.Choose res1 tps1 args1 tpe1 pred1) =>
    ((occurs_free_types x tps1) || ((occurs_free_exprs x args1) || ((occurs_free_type x tpe1) || ((!(decide (x = res1))) && (occurs_free x pred1)))))
  | (Expr.Require pred1 body1) =>
    ((occurs_free x pred1) || (occurs_free x body1))
  | (Expr.Annotated body1) =>
    (occurs_free x body1)
  | (Expr.Ensuring body1 res1 post1) =>
    ((occurs_free x body1) || ((!(decide (x = res1))) && (occurs_free x post1)))
  | (Expr.Assert pred1 body1) =>
    ((occurs_free x pred1) || (occurs_free x body1))
  | (Expr.MatchExpr scrutinee1 cases1) =>
    ((occurs_free x scrutinee1) || (occurs_free_cases x cases1))
  | (Expr.Passes in1 out1 cases1) =>
    ((occurs_free x in1) || ((occurs_free x out1) || (occurs_free_cases x cases1)))
  | (Expr.JVMDivision lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.JVMRemainder lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.JVMShiftLeft lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.JVMAShiftRight lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.JVMLShiftRight lhs1 rhs1) =>
    ((occurs_free x lhs1) || (occurs_free x rhs1))
  | (Expr.FiniteArray elems1) =>
    (occurs_free_exprs x elems1)
  | (Expr.LargeArray elems1 default1 size1) =>
    ((occurs_free_array_entries x elems1) || ((occurs_free x default1) || (occurs_free x size1)))
  | (Expr.ArraySelect array1 index1) =>
    ((occurs_free x array1) || (occurs_free x index1))
  | (Expr.ArrayUpdated array1 index1 value1) =>
    ((occurs_free x array1) || ((occurs_free x index1) || (occurs_free x value1)))
  | (Expr.ArrayLength array1) =>
    (occurs_free x array1)
  | (Expr.Decreases body1) =>
    (occurs_free x body1)
  | (Expr.Max exprs1) =>
    (occurs_free_exprs x exprs1)
  | (Expr.SizedADT id1 tps1 args1 size1) =>
    ((occurs_free_types x tps1) || ((occurs_free_exprs x args1) || (occurs_free x size1)))

def occurs_free_exprs (x : Id) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons e rest) =>
    ((occurs_free x e) || (occurs_free_exprs x rest)))

def occurs_free_entries (x : Id) (es : List ExprPair) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons (ExprPair.ExprPair a b) rest) =>
    (((occurs_free x a) || (occurs_free x b)) || (occurs_free_entries x rest)))

def occurs_free_type (x : Id) (t : Ty) : Bool :=
  match t with
  | Ty.IntegerType =>
    false
  | Ty.BooleanType =>
    false
  | Ty.UnitType =>
    false
  | Ty.CharType =>
    false
  | Ty.RealType =>
    false
  | Ty.StringType =>
    false
  | (Ty.BVType signed1 width1) =>
    false
  | (Ty.FPType exponent1 significand1) =>
    false
  | Ty.RoundingModeType =>
    false
  | (Ty.TypeParameter id1) =>
    false
  | (Ty.TupleType elems1) =>
    (occurs_free_types x elems1)
  | (Ty.SetType elem1) =>
    (occurs_free_type x elem1)
  | (Ty.BagType elem1) =>
    (occurs_free_type x elem1)
  | (Ty.MapType from1 to1) =>
    ((occurs_free_type x from1) || (occurs_free_type x to1))
  | (Ty.FunctionType from1 to1) =>
    ((occurs_free_types x from1) || (occurs_free_type x to1))
  | (Ty.ADTType sort1 args1) =>
    (occurs_free_types x args1)
  | (Ty.RefinementType id1 base1 prop1) =>
    ((occurs_free_type x base1) || ((!(decide (x = id1))) && (occurs_free x prop1)))
  | Ty.PropType =>
    false
  | (Ty.PiType params1 to1) =>
    ((occurs_free_params x params1) || ((!(mem_id x (param_ids params1))) && (occurs_free_type x to1)))
  | (Ty.SigmaType params1 to1) =>
    ((occurs_free_params x params1) || ((!(mem_id x (param_ids params1))) && (occurs_free_type x to1)))
  | (Ty.ArrayType base1) =>
    (occurs_free_type x base1)

def occurs_free_types (x : Id) (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    false
  | (List.cons t rest) =>
    ((occurs_free_type x t) || (occurs_free_types x rest)))

def occurs_free_params (x : Id) (ps : List Param) : Bool :=
  (match ps with
  | List.nil =>
    false
  | (List.cons (Param.Param y t) rest) =>
    ((occurs_free_type x t) || ((!(decide (x = y))) && (occurs_free_params x rest))))

def occurs_free_array_entries (x : Id) (es : List ArrayEntry) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons (ArrayEntry.ArrayEntry _ v) rest) =>
    ((occurs_free x v) || (occurs_free_array_entries x rest)))

def occurs_free_cases (x : Id) (cs : List MatchCase) : Bool :=
  (match cs with
  | List.nil =>
    false
  | (List.cons (MatchCase.MatchCase p g r) rest) =>
    ((occurs_free_pattern x p) || (((!(mem_id x (pattern_ids p List.nil))) && ((occurs_free_guard x g) || (occurs_free x r))) || (occurs_free_cases x rest))))

def occurs_free_guard (x : Id) (g : Option Expr) : Bool :=
  (match g with
  | Option.none =>
    false
  | (Option.some e) =>
    (occurs_free x e))

def occurs_free_pattern (x : Id) (p : Pattern) : Bool :=
  (match p with
  | (Pattern.WildcardPattern _) =>
    false
  | (Pattern.ADTPattern _ _ subs) =>
    (occurs_free_patterns x subs)
  | (Pattern.TuplePattern _ subs) =>
    (occurs_free_patterns x subs)
  | (Pattern.LiteralPattern _ lit) =>
    (occurs_free x lit)
  | (Pattern.AlternativePattern _ subs) =>
    (occurs_free_patterns x subs)
  | (Pattern.RefinementPattern under y pred) =>
    ((occurs_free_pattern x under) || ((!(decide (x = y))) && (occurs_free x pred)))
  | (Pattern.UnapplyPattern _ recs _ tps _ is_empty_tps _ get_tps subs) =>
    ((occurs_free_exprs x recs) || ((occurs_free_types x tps) || ((occurs_free_types x is_empty_tps) || ((occurs_free_types x get_tps) || (occurs_free_patterns x subs))))))

def occurs_free_patterns (x : Id) (ps : List Pattern) : Bool :=
  (match ps with
  | List.nil =>
    false
  | (List.cons p rest) =>
    ((occurs_free_pattern x p) || (occurs_free_patterns x rest)))
end

def trim_vars (e : Expr) (seen : List Id) (vars : List Binding) : List Binding :=
  (match vars with
  | List.nil =>
    List.nil
  | (List.cons (Binding.Binding y v) rest) =>
    (if _h : ((occurs_free y e) = true) ∧ (¬ ((mem_id y seen) = true)) then
      (List.cons (Binding.Binding y v) (trim_vars e (List.cons y seen) rest))
    else
      (trim_vars e (List.cons y seen) rest)))

def capture (env : Env) (e : Expr) : Env :=
  (match env with
  | (Env.Env tys vars) =>
    (Env.Env tys (sort_bindings (trim_vars e List.nil vars))))

def lookup_interpretation (is : List Interpretation) (f : Id) (tps : List Ty) : Result Interpretation :=
  (match is with
  | List.nil =>
    Result.Stuck
  | (List.cons i rest) =>
    (match i with
    | (Interpretation.Interpretation g us _ _) =>
      (if _h : (f = g) ∧ (tps = us) then
        (Result.Ok i)
      else
        (lookup_interpretation rest f tps))))

def append_types (ts : List Ty) (us : List Ty) : List Ty :=
  (match ts with
  | List.nil =>
    us
  | (List.cons t rest) =>
    (List.cons t (append_types rest us)))

mutual
def erase (t : Ty) : Ty :=
  match t with
  | Ty.IntegerType =>
    t
  | Ty.BooleanType =>
    t
  | Ty.UnitType =>
    t
  | Ty.CharType =>
    t
  | Ty.RealType =>
    t
  | Ty.StringType =>
    t
  | (Ty.BVType _ _) =>
    t
  | (Ty.FPType _ _) =>
    t
  | Ty.RoundingModeType =>
    t
  | (Ty.TypeParameter _) =>
    t
  | (Ty.TupleType ts) =>
    (Ty.TupleType (erase_all ts))
  | (Ty.SetType u) =>
    (Ty.SetType (erase u))
  | (Ty.BagType u) =>
    (Ty.BagType (erase u))
  | (Ty.MapType u w) =>
    (Ty.MapType (erase u) (erase w))
  | (Ty.FunctionType ts u) =>
    (Ty.FunctionType (erase_all ts) (erase u))
  | (Ty.ADTType s ts) =>
    (Ty.ADTType s (erase_all ts))
  | (Ty.RefinementType _ u _) =>
    (erase u)
  | Ty.PropType =>
    t
  | (Ty.PiType ps u) =>
    (Ty.FunctionType (erase_params ps) (erase u))
  | (Ty.SigmaType ps u) =>
    (Ty.TupleType (append_types (erase_params ps) (List.cons (erase u) List.nil)))
  | (Ty.ArrayType base) =>
    (Ty.ArrayType (erase base))

def erase_all (ts : List Ty) : List Ty :=
  (match ts with
  | List.nil =>
    List.nil
  | (List.cons t rest) =>
    (List.cons (erase t) (erase_all rest)))

def erase_params (ps : List Param) : List Ty :=
  (match ps with
  | List.nil =>
    List.nil
  | (List.cons (Param.Param _ t) rest) =>
    (List.cons (erase t) (erase_params rest)))
end

def gcd (a : Int) (b : Int) : Int :=
  (if _h : b = (0 : Int) then
    a
  else
    (gcd b (a % b)))
termination_by b.natAbs
decreasing_by
  have := Int.emod_nonneg a _h
  have := Int.emod_lt a _h
  omega

def abs (a : Int) : Int :=
  (if _h : a < (0 : Int) then
    ((0 : Int) - a)
  else
    a)

def real (n : Int) (d : Int) : Result Value :=
  (if _h : d = (0 : Int) then
    Result.Stuck
  else
    (let g := (gcd (abs n) (abs d))
    (let s := (if _h : d < (0 : Int) then
        ((0 : Int) - (1 : Int))
      else
        (1 : Int))
    (Result.Ok (Value.RealV (s * (n / g)) (s * (d / g)))))))

def pow2 (n : Int) : Int :=
  (if _h : n ≤ (0 : Int) then
    (1 : Int)
  else
    ((2 : Int) * (pow2 (n - (1 : Int)))))
termination_by n.toNat
decreasing_by omega

def fp_exp (e : Int) (s : Int) (x : Int) : Int :=
  ((x / (pow2 (s - (1 : Int)))) % (pow2 e))

def fp_max_exp (e : Int) : Int :=
  ((pow2 e) - (1 : Int))

def fp_frac (s : Int) (x : Int) : Int :=
  (x % (pow2 (s - (1 : Int))))

def fp_nan (e : Int) (s : Int) (x : Int) : Bool :=
  ((decide ((fp_exp e s x) = (fp_max_exp e))) && (!(decide ((fp_frac s x) = (0 : Int)))))

def fp_bits (e : Int) (s : Int) (neg : Bool) (be : Int) (f : Int) : Int :=
  ((if _h : neg = true then
    (pow2 ((e + s) - (1 : Int)))
  else
    (0 : Int)) + ((be * (pow2 (s - (1 : Int)))) + f))

def fp_nan_bits (e : Int) (s : Int) : Int :=
  (fp_bits e s false (fp_max_exp e) (pow2 (s - (2 : Int))))

def fp_canonical (e : Int) (s : Int) (x : Int) : Int :=
  (if _h : (fp_nan e s x) = true then
    (fp_nan_bits e s)
  else
    x)

def append_chars (xs : List Int) (ys : List Int) : List Int :=
  (match xs with
  | List.nil =>
    ys
  | (List.cons x rest) =>
    (List.cons x (append_chars rest ys)))

def take (n : Int) (xs : List Int) : List Int :=
  (if _h : n ≤ (0 : Int) then
    List.nil
  else
    (match xs with
    | List.nil =>
      List.nil
    | (List.cons x rest) =>
      (List.cons x (take (n - (1 : Int)) rest))))

def drop (n : Int) (xs : List Int) : List Int :=
  (if _h : n ≤ (0 : Int) then
    xs
  else
    (match xs with
    | List.nil =>
      List.nil
    | (List.cons _ rest) =>
      (drop (n - (1 : Int)) rest)))

def length (xs : List Int) : Int :=
  (match xs with
  | List.nil =>
    (0 : Int)
  | (List.cons _ rest) =>
    ((1 : Int) + (length rest)))

def same_bv (s : Bool) (w : Int) (t : Bool) (v : Int) : Bool :=
  ((decide (s = t)) && (decide (w = v)))

def bv (s : Bool) (w : Int) (x : Int) : Value :=
  (Value.BVV s w (x % (pow2 w)))

def arith_plus (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (Result.Ok (Value.IntV (x + y)))
    | _ =>
      Result.Stuck)
  | (Value.RealV n d) =>
    (match b with
    | (Value.RealV m e) =>
      (real ((n * e) + (m * d)) (d * e))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (bv s w (x + y)))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def arith_minus (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (Result.Ok (Value.IntV (x - y)))
    | _ =>
      Result.Stuck)
  | (Value.RealV n d) =>
    (match b with
    | (Value.RealV m e) =>
      (real ((n * e) - (m * d)) (d * e))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (bv s w (x - y)))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def arith_neg (a : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (Result.Ok (Value.IntV ((0 : Int) - x)))
  | (Value.RealV n d) =>
    (Result.Ok (Value.RealV ((0 : Int) - n) d))
  | (Value.BVV s w x) =>
    (Result.Ok (bv s w ((0 : Int) - x)))
  | _ =>
    Result.Stuck)

def arith_times (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (Result.Ok (Value.IntV (x * y)))
    | _ =>
      Result.Stuck)
  | (Value.RealV n d) =>
    (match b with
    | (Value.RealV m e) =>
      (real (n * m) (d * e))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (bv s w (x * y)))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def twos (w : Int) (x : Int) : Int :=
  (if _h : (pow2 (w - (1 : Int))) ≤ x then
    (x - (pow2 w))
  else
    x)

def bv_int (s : Bool) (w : Int) (x : Int) : Int :=
  (if _h : s = true then
    (twos w x)
  else
    x)

def tdiv (a : Int) (b : Int) : Int :=
  (if _h : (0 : Int) ≤ a then
    (a / b)
  else
    ((0 : Int) - (((0 : Int) - a) / b)))

def arith_div (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (if _h : y = (0 : Int) then
        Result.Stuck
      else
        (Result.Ok (Value.IntV (x / y))))
    | _ =>
      Result.Stuck)
  | (Value.RealV n d) =>
    (match b with
    | (Value.RealV m e) =>
      (if _h : m = (0 : Int) then
        Result.Stuck
      else
        (real (n * e) (d * m)))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (let i := (bv_int s w x)
        (let j := (bv_int s w y)
        (if _h : j = (0 : Int) then
          (if _h : s = true then
            (Result.Ok (bv s w (if _h : (0 : Int) ≤ i then
              ((0 : Int) - (1 : Int))
            else
              (1 : Int))))
          else
            (Result.Ok (bv s w ((pow2 w) - (1 : Int)))))
        else
          (Result.Ok (bv s w (tdiv i j))))))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def trem (a : Int) (b : Int) : Int :=
  (a - (b * (tdiv a b)))

def arith_rem (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (if _h : y = (0 : Int) then
        Result.Stuck
      else
        (Result.Ok (Value.IntV (x % y))))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (let i := (bv_int s w x)
        (let j := (bv_int s w y)
        (if _h : j = (0 : Int) then
          (Result.Ok a)
        else
          (Result.Ok (bv s w (trem i j))))))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def arith_mod (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (if _h : y = (0 : Int) then
        Result.Stuck
      else
        (Result.Ok (Value.IntV (x % y))))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (let i := (bv_int s w x)
        (let j := (bv_int s w y)
        (if _h : j = (0 : Int) then
          (Result.Ok a)
        else
          (let r := (i % j)
          (Result.Ok (bv s w (if _h : (j < (0 : Int)) ∧ (¬ (r = (0 : Int))) then
            (r + j)
          else
            r)))))))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def arith_lt (a : Value) (b : Value) : Result Bool :=
  (match a with
  | (Value.IntV x) =>
    (match b with
    | (Value.IntV y) =>
      (Result.Ok (decide (x < y)))
    | _ =>
      Result.Stuck)
  | (Value.RealV n d) =>
    (match b with
    | (Value.RealV m e) =>
      (Result.Ok (decide ((n * e) < (m * d))))
    | _ =>
      Result.Stuck)
  | (Value.CharV x) =>
    (match b with
    | (Value.CharV y) =>
      (Result.Ok (decide (x < y)))
    | _ =>
      Result.Stuck)
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (decide ((bv_int s w x) < (bv_int s w y))))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def arith_le (a : Value) (b : Value) : Result Bool :=
  (match (arith_lt b a) with
  | Result.Ok lt =>
    (Result.Ok (!lt))
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)

def shift_amount (w : Int) (y : Int) : Int :=
  (if _h : w ≤ y then
    w
  else
    y)

def bit (a : Int) : Int :=
  (a % (2 : Int))

def bit_and (a : Int) (b : Int) : Int :=
  (if _h : (a ≤ (0 : Int)) ∨ (b ≤ (0 : Int)) then
    (0 : Int)
  else
    (((2 : Int) * (bit_and (a / (2 : Int)) (b / (2 : Int)))) + ((bit a) * (bit b))))
termination_by a.toNat
decreasing_by omega

def bit_or (a : Int) (b : Int) : Int :=
  (if _h : a ≤ (0 : Int) then
    b
  else
    (if _h : b ≤ (0 : Int) then
      a
    else
      (((2 : Int) * (bit_or (a / (2 : Int)) (b / (2 : Int)))) + (((bit a) + (bit b)) - ((bit a) * (bit b))))))
termination_by a.toNat
decreasing_by omega

def bit_xor (a : Int) (b : Int) : Int :=
  (if _h : a ≤ (0 : Int) then
    b
  else
    (if _h : b ≤ (0 : Int) then
      a
    else
      (((2 : Int) * (bit_xor (a / (2 : Int)) (b / (2 : Int)))) + (((bit a) + (bit b)) % (2 : Int)))))
termination_by a.toNat
decreasing_by omega

def bit_op (op : BitOp) (s : Bool) (w : Int) (x : Int) (y : Int) : Value :=
  (let k := (pow2 (shift_amount w y))
  (match op with
  | BitOp.AndOp =>
    (Value.BVV s w (bit_and x y))
  | BitOp.OrOp =>
    (Value.BVV s w (bit_or x y))
  | BitOp.XorOp =>
    (Value.BVV s w (bit_xor x y))
  | BitOp.ShiftLeftOp =>
    (bv s w (x * k))
  | BitOp.AShiftRightOp =>
    (bv s w ((twos w x) / k))
  | BitOp.LShiftRightOp =>
    (Value.BVV s w (x / k))))

def bv_binary (op : BitOp) (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (bit_op op s w x y))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def bv_cast (a : Value) (v : Int) : Result Value :=
  (match a with
  | (Value.BVV s w x) =>
    (Result.Ok (bv s v (bv_int s w x)))
  | _ =>
    Result.Stuck)

def fp_inf (e : Int) (s : Int) (x : Int) : Bool :=
  ((decide ((fp_exp e s x) = (fp_max_exp e))) && (decide ((fp_frac s x) = (0 : Int))))

def fp_sign (e : Int) (s : Int) (x : Int) : Bool :=
  (decide ((pow2 ((e + s) - (1 : Int))) ≤ x))

def rat_cmp (a : Rat) (b : Rat) : Int :=
  (match a with
  | (Rat.Rat n d) =>
    (match b with
    | (Rat.Rat m k) =>
      (if _h : (n * k) < (m * d) then
        ((0 : Int) - (1 : Int))
      else
        (if _h : (n * k) = (m * d) then
          (0 : Int)
        else
          (1 : Int)))))

def fp_bias (e : Int) : Int :=
  ((pow2 (e - (1 : Int))) - (1 : Int))

def fp_rat (e : Int) (s : Int) (x : Int) : Rat :=
  (let be := (fp_exp e s x)
  (let f := (fp_frac s x)
  (let m := (if _h : be = (0 : Int) then
      f
    else
      (f + (pow2 (s - (1 : Int)))))
  (let k := (((if _h : be = (0 : Int) then
      (1 : Int)
    else
      be) - (fp_bias e)) - (s - (1 : Int)))
  (let sg := (if _h : (fp_sign e s x) = true then
      ((0 : Int) - (1 : Int))
    else
      (1 : Int))
  (if _h : k < (0 : Int) then
    (Rat.Rat (sg * m) (pow2 ((0 : Int) - k)))
  else
    (Rat.Rat (sg * (m * (pow2 k))) (1 : Int))))))))

def fp_cmp (e : Int) (s : Int) (x : Int) (y : Int) : Int :=
  (if _h : (fp_inf e s x) = true then
    (if _h : ((fp_inf e s y) = true) ∧ ((fp_sign e s x) = (fp_sign e s y)) then
      (0 : Int)
    else
      (if _h : (fp_sign e s x) = true then
        ((0 : Int) - (1 : Int))
      else
        (1 : Int)))
  else
    (if _h : (fp_inf e s y) = true then
      (if _h : (fp_sign e s y) = true then
        (1 : Int)
      else
        ((0 : Int) - (1 : Int)))
    else
      (rat_cmp (fp_rat e s x) (fp_rat e s y))))

def fp_rel (rel : FPRel) (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.FPV e s x) =>
    (match b with
    | (Value.FPV e2 s2 y) =>
      (if _h : (e = e2) ∧ (s = s2) then
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_nan e s y) = true) then
          (Result.Ok (Value.BoolV false))
        else
          (let c := (fp_cmp e s x y)
          (match rel with
          | FPRel.FPEqRel =>
            (Result.Ok (Value.BoolV (decide (c = (0 : Int)))))
          | FPRel.FPLtRel =>
            (Result.Ok (Value.BoolV (decide (c < (0 : Int)))))
          | FPRel.FPLeRel =>
            (Result.Ok (Value.BoolV (decide (c ≤ (0 : Int))))))))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def rat_add (a : Rat) (b : Rat) : Rat :=
  (match a with
  | (Rat.Rat n d) =>
    (match b with
    | (Rat.Rat m k) =>
      (Rat.Rat ((n * k) + (m * d)) (d * k))))

def rat_num (a : Rat) : Int :=
  (match a with
  | (Rat.Rat n _) =>
    n)

def fp_zero (e : Int) (s : Int) (x : Int) : Bool :=
  ((decide ((fp_exp e s x) = (0 : Int))) && (decide ((fp_frac s x) = (0 : Int))))

def fp_zero_bits (e : Int) (s : Int) (neg : Bool) : Int :=
  (fp_bits e s neg (0 : Int) (0 : Int))

def is_rtn (rm : RoundingMode) : Bool :=
  (match rm with
  | RoundingMode.RTN =>
    true
  | _ =>
    false)

def bitlen (n : Int) : Int :=
  (if _h : n ≤ (0 : Int) then
    (0 : Int)
  else
    ((1 : Int) + (bitlen (n / (2 : Int)))))
termination_by n.toNat
decreasing_by omega

def rat_ilog2 (a : Rat) : Int :=
  (match a with
  | (Rat.Rat n d) =>
    (let k := ((bitlen n) - (bitlen d))
    (if _h : k < (0 : Int) then
      (if _h : (n * (pow2 ((0 : Int) - k))) < d then
        (k - (1 : Int))
      else
        k)
    else
      (if _h : n < (d * (pow2 k)) then
        (k - (1 : Int))
      else
        k))))

def scaled (n : Int) (d : Int) (p : Int) : Rat :=
  (if _h : p < (0 : Int) then
    (Rat.Rat n (d * (pow2 ((0 : Int) - p))))
  else
    (Rat.Rat (n * (pow2 p)) d))

def fp_inf_bits (e : Int) (s : Int) (neg : Bool) : Int :=
  (fp_bits e s neg (fp_max_exp e) (0 : Int))

def fp_overflow (rm : RoundingMode) (e : Int) (s : Int) (neg : Bool) : Int :=
  (if _h : (match rm with
    | RoundingMode.RNE =>
      true
    | RoundingMode.RNA =>
      true
    | RoundingMode.RTP =>
      (!neg)
    | RoundingMode.RTN =>
      neg
    | RoundingMode.RTZ =>
      false) = true then
    (fp_inf_bits e s neg)
  else
    (fp_bits e s neg ((fp_max_exp e) - (1 : Int)) ((pow2 (s - (1 : Int))) - (1 : Int))))

def fp_pack (rm : RoundingMode) (e : Int) (s : Int) (neg : Bool) (qe : Int) (m : Int) : Int :=
  (let carry := (decide (m = (pow2 s)))
  (let m2 := (if _h : carry = true then
      (pow2 (s - (1 : Int)))
    else
      m)
  (let qe2 := (if _h : carry = true then
      (qe + (1 : Int))
    else
      qe)
  (if _h : m2 = (0 : Int) then
    (fp_zero_bits e s neg)
  else
    (if _h : m2 < (pow2 (s - (1 : Int))) then
      (fp_bits e s neg (0 : Int) m2)
    else
      (let be := ((qe2 + (s - (1 : Int))) + (fp_bias e))
      (if _h : (fp_max_exp e) ≤ be then
        (fp_overflow rm e s neg)
      else
        (fp_bits e s neg be (m2 - (pow2 (s - (1 : Int))))))))))))

def round_up (rm : RoundingMode) (neg : Bool) (i : Int) (c : Int) (inexact : Bool) : Bool :=
  (if _h : ¬ (inexact = true) then
    false
  else
    (match rm with
    | RoundingMode.RNE =>
      ((decide ((0 : Int) < c)) || ((decide (c = (0 : Int))) && (decide ((i % (2 : Int)) = (1 : Int)))))
    | RoundingMode.RNA =>
      (decide ((0 : Int) ≤ c))
    | RoundingMode.RTP =>
      (!neg)
    | RoundingMode.RTN =>
      neg
    | RoundingMode.RTZ =>
      false))

def sign_cmp (a : Int) (b : Int) : Int :=
  (if _h : a < b then
    ((0 : Int) - (1 : Int))
  else
    (if _h : a = b then
      (0 : Int)
    else
      (1 : Int)))

def fp_round (rm : RoundingMode) (e : Int) (s : Int) (q : Rat) : Int :=
  (match q with
  | (Rat.Rat n d) =>
    (let neg := (decide (n < (0 : Int)))
    (let a := (Rat.Rat (abs n) d)
    (let emin := ((1 : Int) - (fp_bias e))
    (let k := (rat_ilog2 a)
    (let qe := ((if _h : k < emin then
        emin
      else
        k) - (s - (1 : Int)))
    (match (scaled (abs n) d ((0 : Int) - qe)) with
    | (Rat.Rat sn sd) =>
      (let i := (sn / sd)
      (let r := (sn % sd)
      (fp_pack rm e s neg qe (i + (if _h : (round_up rm neg i (sign_cmp ((2 : Int) * r) sd) (!(decide (r = (0 : Int))))) = true then
        (1 : Int)
      else
        (0 : Int)))))))))))))

def fp_add (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (y : Int) : Int :=
  (if _h : ((fp_nan e s x) = true) ∨ ((fp_nan e s y) = true) then
    (fp_nan_bits e s)
  else
    (if _h : (fp_inf e s x) = true then
      (if _h : ((fp_inf e s y) = true) ∧ (¬ ((fp_sign e s x) = (fp_sign e s y))) then
        (fp_nan_bits e s)
      else
        x)
    else
      (if _h : (fp_inf e s y) = true then
        y
      else
        (let q := (rat_add (fp_rat e s x) (fp_rat e s y))
        (if _h : (rat_num q) = (0 : Int) then
          (if _h : (((fp_zero e s x) = true) ∧ ((fp_zero e s y) = true)) ∧ ((fp_sign e s x) = (fp_sign e s y)) then
            x
          else
            (fp_zero_bits e s (is_rtn rm)))
        else
          (fp_round rm e s q))))))

def fp_neg (e : Int) (s : Int) (x : Int) : Int :=
  (if _h : (fp_nan e s x) = true then
    (fp_nan_bits e s)
  else
    (if _h : (fp_sign e s x) = true then
      (x - (pow2 ((e + s) - (1 : Int))))
    else
      (x + (pow2 ((e + s) - (1 : Int))))))

def rat_mul (a : Rat) (b : Rat) : Rat :=
  (match a with
  | (Rat.Rat n d) =>
    (match b with
    | (Rat.Rat m k) =>
      (Rat.Rat (n * m) (d * k))))

def fp_mul (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (y : Int) : Int :=
  (let neg := (!(decide ((fp_sign e s x) = (fp_sign e s y))))
  (if _h : ((fp_nan e s x) = true) ∨ ((fp_nan e s y) = true) then
    (fp_nan_bits e s)
  else
    (if _h : ((fp_inf e s x) = true) ∨ ((fp_inf e s y) = true) then
      (if _h : ((fp_zero e s x) = true) ∨ ((fp_zero e s y) = true) then
        (fp_nan_bits e s)
      else
        (fp_inf_bits e s neg))
    else
      (if _h : ((fp_zero e s x) = true) ∨ ((fp_zero e s y) = true) then
        (fp_zero_bits e s neg)
      else
        (fp_round rm e s (rat_mul (fp_rat e s x) (fp_rat e s y)))))))

def rat_div (a : Rat) (b : Rat) : Rat :=
  (match a with
  | (Rat.Rat n d) =>
    (match b with
    | (Rat.Rat m k) =>
      (if _h : m < (0 : Int) then
        (Rat.Rat ((0 : Int) - (n * k)) ((0 : Int) - (d * m)))
      else
        (Rat.Rat (n * k) (d * m)))))

def fp_div (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (y : Int) : Int :=
  (let neg := (!(decide ((fp_sign e s x) = (fp_sign e s y))))
  (if _h : (((fp_nan e s x) = true) ∨ ((fp_nan e s y) = true)) ∨ ((((fp_inf e s x) = true) ∧ ((fp_inf e s y) = true)) ∨ (((fp_zero e s x) = true) ∧ ((fp_zero e s y) = true))) then
    (fp_nan_bits e s)
  else
    (if _h : (fp_inf e s x) = true then
      (fp_inf_bits e s neg)
    else
      (if _h : (fp_inf e s y) = true then
        (fp_zero_bits e s neg)
      else
        (if _h : (fp_zero e s y) = true then
          (fp_inf_bits e s neg)
        else
          (if _h : (fp_zero e s x) = true then
            (fp_zero_bits e s neg)
          else
            (fp_round rm e s (rat_div (fp_rat e s x) (fp_rat e s y)))))))))

def fp_max (e : Int) (s : Int) (x : Int) (y : Int) (max : Bool) : Int :=
  (if _h : (fp_nan e s x) = true then
    (fp_canonical e s y)
  else
    (if _h : (fp_nan e s y) = true then
      x
    else
      (if _h : ((fp_zero e s x) = true) ∧ ((fp_zero e s y) = true) then
        (if _h : max = (fp_sign e s x) then
          y
        else
          x)
      else
        (if _h : max = (decide ((fp_cmp e s x y) < (0 : Int))) then
          y
        else
          x))))

def fp_op (op : FPOp) (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (y : Int) : Int :=
  (match op with
  | FPOp.FPAddOp =>
    (fp_add rm e s x y)
  | FPOp.FPSubOp =>
    (fp_add rm e s x (fp_neg e s y))
  | FPOp.FPMulOp =>
    (fp_mul rm e s x y)
  | FPOp.FPDivOp =>
    (fp_div rm e s x y)
  | FPOp.FPMinOp =>
    (fp_max e s x y false)
  | FPOp.FPMaxOp =>
    (fp_max e s x y true))

def fp_binary (op : FPOp) (rm : RoundingMode) (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.FPV e s x) =>
    (match b with
    | (Value.FPV e2 s2 y) =>
      (if _h : (e = e2) ∧ (s = s2) then
        (Result.Ok (Value.FPV e s (fp_op op rm e s x y)))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def fp_fma (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (y : Int) (z : Int) : Int :=
  (let neg := (!(decide ((fp_sign e s x) = (fp_sign e s y))))
  (if _h : (((fp_nan e s x) = true) ∨ ((fp_nan e s y) = true)) ∨ ((fp_nan e s z) = true) then
    (fp_nan_bits e s)
  else
    (if _h : ((fp_inf e s x) = true) ∨ ((fp_inf e s y) = true) then
      (if _h : (((fp_zero e s x) = true) ∨ ((fp_zero e s y) = true)) ∨ (((fp_inf e s z) = true) ∧ (¬ ((fp_sign e s z) = neg))) then
        (fp_nan_bits e s)
      else
        (fp_inf_bits e s neg))
    else
      (if _h : (fp_inf e s z) = true then
        z
      else
        (let q := (rat_add (rat_mul (fp_rat e s x) (fp_rat e s y)) (fp_rat e s z))
        (if _h : (rat_num q) = (0 : Int) then
          (if _h : (((fp_zero e s x) = true) ∨ ((fp_zero e s y) = true)) ∧ (((fp_zero e s z) = true) ∧ ((fp_sign e s z) = neg)) then
            z
          else
            (fp_zero_bits e s (is_rtn rm)))
        else
          (fp_round rm e s q)))))))

def fp_abs (e : Int) (s : Int) (x : Int) : Int :=
  (if _h : (fp_sign e s x) = true then
    (fp_neg e s x)
  else
    (fp_canonical e s x))

def round_rat_int (rm : RoundingMode) (q : Rat) : Int :=
  (match q with
  | (Rat.Rat n d) =>
    (let neg := (decide (n < (0 : Int)))
    (let i := ((abs n) / d)
    (let r := ((abs n) % d)
    (let m := (i + (if _h : (round_up rm neg i (sign_cmp ((2 : Int) * r) d) (!(decide (r = (0 : Int))))) = true then
        (1 : Int)
      else
        (0 : Int)))
    (if _h : neg = true then
      ((0 : Int) - m)
    else
      m))))))

def fp_round_integral (rm : RoundingMode) (e : Int) (s : Int) (x : Int) : Int :=
  (if _h : (((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true)) ∨ ((fp_zero e s x) = true) then
    (fp_canonical e s x)
  else
    (let m := (round_rat_int rm (fp_rat e s x))
    (if _h : m = (0 : Int) then
      (fp_zero_bits e s (fp_sign e s x))
    else
      (fp_round rm e s (Rat.Rat m (1 : Int))))))

def isqrt_from (n : Int) (x : Int) : Int :=
  (let y := ((x + (n / x)) / (2 : Int))
  (if _h : ((0 : Int) < y) ∧ (y < x) then
    (isqrt_from n y)
  else
    x))
termination_by x.toNat
decreasing_by omega

def isqrt (n : Int) : Int :=
  (if _h : n ≤ (0 : Int) then
    (0 : Int)
  else
    (isqrt_from n (pow2 (((bitlen n) + (1 : Int)) / (2 : Int)))))

def fp_sqrt (rm : RoundingMode) (e : Int) (s : Int) (x : Int) : Int :=
  (if _h : (fp_nan e s x) = true then
    (fp_nan_bits e s)
  else
    (if _h : (fp_zero e s x) = true then
      x
    else
      (if _h : (fp_sign e s x) = true then
        (fp_nan_bits e s)
      else
        (if _h : (fp_inf e s x) = true then
          x
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (let k := ((rat_ilog2 (Rat.Rat n d)) / (2 : Int))
            (let emin := ((1 : Int) - (fp_bias e))
            (let qe := ((if _h : k < emin then
                emin
              else
                k) - (s - (1 : Int)))
            (match (scaled n d ((2 : Int) - ((2 : Int) * qe))) with
            | (Rat.Rat sn sd) =>
              (let m := (sn / sd)
              (let exact := (decide ((sn % sd) = (0 : Int)))
              (let t := (isqrt m)
              (let i := (t / (2 : Int))
              (let half := (decide ((t % (2 : Int)) = (1 : Int)))
              (let sticky := ((!exact) || (!(decide ((t * t) = m))))
              (let c := (if _h : half = true then
                  (if _h : sticky = true then
                    (1 : Int)
                  else
                    (0 : Int))
                else
                  ((0 : Int) - (1 : Int)))
              (fp_pack rm e s false qe (i + (if _h : (round_up rm false i c (half || sticky)) = true then
                (1 : Int)
              else
                (0 : Int))))))))))))))))))))

def fp_of_rat (rm : RoundingMode) (e : Int) (s : Int) (q : Rat) : Int :=
  (if _h : (rat_num q) = (0 : Int) then
    (fp_zero_bits e s false)
  else
    (fp_round rm e s q))

def fp_cast (rm : RoundingMode) (e : Int) (s : Int) (v : Value) : Result Int :=
  (match v with
  | (Value.FPV e2 s2 x) =>
    (if _h : (fp_nan e2 s2 x) = true then
      (Result.Ok (fp_nan_bits e s))
    else
      (if _h : (fp_inf e2 s2 x) = true then
        (Result.Ok (fp_inf_bits e s (fp_sign e2 s2 x)))
      else
        (if _h : (fp_zero e2 s2 x) = true then
          (Result.Ok (fp_zero_bits e s (fp_sign e2 s2 x)))
        else
          (Result.Ok (fp_round rm e s (fp_rat e2 s2 x))))))
  | (Value.BVV sg w x) =>
    (Result.Ok (fp_of_rat rm e s (Rat.Rat (bv_int sg w x) (1 : Int))))
  | (Value.RealV n d) =>
    (Result.Ok (fp_of_rat rm e s (Rat.Rat n d)))
  | _ =>
    Result.Stuck)

def fp_to_int (rm : RoundingMode) (e : Int) (s : Int) (x : Int) (lo : Int) (hi : Int) : Int :=
  (if _h : (fp_nan e s x) = true then
    (0 : Int)
  else
    (if _h : (fp_inf e s x) = true then
      (if _h : (fp_sign e s x) = true then
        lo
      else
        hi)
    else
      (let m := (round_rat_int rm (fp_rat e s x))
      (if _h : m < lo then
        lo
      else
        (if _h : hi < m then
          hi
        else
          m)))))

def fp_class (k : FPClass) (v : Value) : Result Value :=
  (match v with
  | (Value.FPV e s x) =>
    (let be := (fp_exp e s x)
    (let nan := (fp_nan e s x)
    (match k with
    | FPClass.ZeroClass =>
      (Result.Ok (Value.BoolV (fp_zero e s x)))
    | FPClass.InfiniteClass =>
      (Result.Ok (Value.BoolV (fp_inf e s x)))
    | FPClass.NaNClass =>
      (Result.Ok (Value.BoolV nan))
    | FPClass.NegativeClass =>
      (Result.Ok (Value.BoolV ((!nan) && (fp_sign e s x))))
    | FPClass.PositiveClass =>
      (Result.Ok (Value.BoolV ((!nan) && (!(fp_sign e s x)))))
    | FPClass.NormalClass =>
      (Result.Ok (Value.BoolV ((!(decide (be = (0 : Int)))) && (!(decide (be = (fp_max_exp e)))))))
    | FPClass.SubnormalClass =>
      (Result.Ok (Value.BoolV ((decide (be = (0 : Int))) && (!(fp_zero e s x))))))))
  | _ =>
    Result.Stuck)

def nth (vs : List Value) (i : Int) : Result Value :=
  (match vs with
  | List.nil =>
    Result.Stuck
  | (List.cons v rest) =>
    (if _h : i = (1 : Int) then
      (Result.Ok v)
    else
      (nth rest (i - (1 : Int)))))

mutual
def has_closure (v : Value) : Bool :=
  (match v with
  | (Value.ClosureV _ _ _) =>
    true
  | (Value.TupleV xs) =>
    (any_has_closure xs)
  | (Value.ADTV _ _ xs) =>
    (any_has_closure xs)
  | _ =>
    false)

def any_has_closure (xs : List Value) : Bool :=
  (match xs with
  | List.nil =>
    false
  | (List.cons x rest) =>
    ((has_closure x) || (any_has_closure rest)))
end

def set_insert (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (v : Value) : Result (List Value) :=
  (if _h : (has_closure v) = true then
    (Result.Ok (List.cons v xs))
  else
    (match (O.set_contains P fuel xs v) with
    | Result.Ok in_ =>
      (if _h : in_ = true then
        (Result.Ok xs)
      else
        (Result.Ok (List.cons v xs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def set_insert_all (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (vs : List Value) : Result (List Value) :=
  (match vs with
  | List.nil =>
    (Result.Ok xs)
  | (List.cons v rest) =>
    (match (set_insert O P fuel xs v) with
    | Result.Ok ys =>
      (set_insert_all O P fuel ys rest)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def set_elems (v : Value) : List Value :=
  (match v with
  | (Value.SetV _ xs) =>
    xs
  | _ =>
    List.nil)

def set_with (v : Value) (xs : List Value) : Value :=
  (match v with
  | (Value.SetV base _) =>
    (Value.SetV base xs)
  | _ =>
    v)

def set_filter (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) (keep : Bool) : Result (List Value) :=
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons x rest) =>
    (match (O.set_contains P fuel ys x) with
    | Result.Ok in_ =>
      (match (set_filter O P fuel rest ys keep) with
      | Result.Ok zs =>
        (if _h : in_ = keep then
          (Result.Ok (List.cons x zs))
        else
          (Result.Ok zs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def bag_remove (O : Oracle) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) : Result (List BagEntry) :=
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (match (O.value_eq P fuel x v) with
    | Result.Ok same =>
      (if _h : same = true then
        (Result.Ok rest)
      else
        (match (bag_remove O P fuel rest v) with
        | Result.Ok ys =>
          (Result.Ok (List.cons (BagEntry.BagEntry x n) ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def bag_set (O : Oracle) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (n : Int) : Result (List BagEntry) :=
  (match (bag_remove O P fuel xs v) with
  | Result.Ok ys =>
    (if _h : (0 : Int) < n then
      (Result.Ok (List.cons (BagEntry.BagEntry v n) ys))
    else
      (Result.Ok ys))
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)

def bag_entries (v : Value) : List BagEntry :=
  (match v with
  | (Value.BagV _ xs) =>
    xs
  | _ =>
    List.nil)

def bag_with (v : Value) (xs : List BagEntry) : Value :=
  (match v with
  | (Value.BagV base _) =>
    (Value.BagV base xs)
  | _ =>
    v)

def min (a : Int) (b : Int) : Int :=
  (if _h : a < b then
    a
  else
    b)

def bag_combine (op : BagOp) (a : Int) (b : Int) : Int :=
  (match op with
  | BagOp.IntersectionOp =>
    (min a b)
  | BagOp.UnionOp =>
    (a + b)
  | BagOp.DifferenceOp =>
    (a - b))

def bag_merge (O : Oracle) (P : Program) (fuel : Int) (op : BagOp) (acc : List BagEntry) (xs : List BagEntry) (ys : List BagEntry) : Result (List BagEntry) :=
  (match xs with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (match (O.bag_get P fuel ys x) with
    | Result.Ok m =>
      (match (bag_set O P fuel acc x (bag_combine op n m)) with
      | Result.Ok acc2 =>
        (bag_merge O P fuel op acc2 rest ys)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def bag_add_all (O : Oracle) (P : Program) (fuel : Int) (acc : List BagEntry) (xs : List BagEntry) : Result (List BagEntry) :=
  (match xs with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (BagEntry.BagEntry x n) rest) =>
    (match (O.bag_get P fuel acc x) with
    | Result.Ok m =>
      (match (bag_set O P fuel acc x (m + n)) with
      | Result.Ok acc2 =>
        (bag_add_all O P fuel acc2 rest)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def map_remove (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) : Result (List MapEntry) :=
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (MapEntry.MapEntry x v) rest) =>
    (match (O.value_eq P fuel x k) with
    | Result.Ok same =>
      (if _h : same = true then
        (Result.Ok rest)
      else
        (match (map_remove O P fuel rest k) with
        | Result.Ok ys =>
          (Result.Ok (List.cons (MapEntry.MapEntry x v) ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def map_put (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (v : Value) : Result (List MapEntry) :=
  (match (map_remove O P fuel xs k) with
  | Result.Ok ys =>
    (Result.Ok (List.cons (MapEntry.MapEntry k v) ys))
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)

def map_without (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (ks : List Value) : Result (List MapEntry) :=
  (match xs with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (MapEntry.MapEntry k v) rest) =>
    (match (O.set_contains P fuel ks k) with
    | Result.Ok in_ =>
      (match (map_without O P fuel rest ks) with
      | Result.Ok ys =>
        (if _h : in_ = true then
          (Result.Ok ys)
        else
          (Result.Ok (List.cons (MapEntry.MapEntry k v) ys)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def map_take (O : Oracle) (P : Program) (fuel : Int) (acc : List MapEntry) (ks : List Value) (xs : List MapEntry) (d : Value) : Result (List MapEntry) :=
  (match ks with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons k rest) =>
    (match (O.map_get P fuel xs k d) with
    | Result.Ok v =>
      (match (map_put O P fuel acc k v) with
      | Result.Ok acc2 =>
        (map_take O P fuel acc2 rest xs d)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))

def bind_binder (b : Option Id) (v : Value) (bs : List Binding) : List Binding :=
  (match b with
  | Option.none =>
    bs
  | (Option.some x) =>
    (List.cons (Binding.Binding x v) bs))

def add_binder (b : Option Id) (v : Value) (m : Option (List Binding)) : Option (List Binding) :=
  (match m with
  | Option.none =>
    Option.none
  | (Option.some bs) =>
    (Option.some (bind_binder b v bs)))

def append_values (xs : List Value) (ys : List Value) : List Value :=
  (match xs with
  | List.nil =>
    ys
  | (List.cons x rest) =>
    (List.cons x (append_values rest ys)))

def unapplied (g : Value) (n : Int) : List Value :=
  (if _h : n = (1 : Int) then
    (List.cons g List.nil)
  else
    (match g with
    | (Value.TupleV vs) =>
      vs
    | _ =>
      List.nil))

def patterns_length (ps : List Pattern) : Int :=
  (match ps with
  | List.nil =>
    (0 : Int)
  | (List.cons _ rest) =>
    ((1 : Int) + (patterns_length rest)))

def zero_divisor (b : Value) : Bool :=
  (match b with
  | (Value.IntV y) =>
    (decide (y = (0 : Int)))
  | (Value.BVV _ _ y) =>
    (decide (y = (0 : Int)))
  | _ =>
    false)

def jvm_shift (op : BitOp) (a : Value) (b : Value) : Result Value :=
  (match a with
  | (Value.BVV s w x) =>
    (match b with
    | (Value.BVV t v y) =>
      (if _h : (same_bv s w t v) = true then
        (Result.Ok (bit_op op s w x (y % w)))
      else
        Result.Stuck)
    | _ =>
      Result.Stuck)
  | _ =>
    Result.Stuck)

def entry_at (es : List ArrayEntryValue) (i : Int) (d : Value) : Value :=
  (match es with
  | List.nil =>
    d
  | (List.cons (ArrayEntryValue.ArrayEntryValue j v) rest) =>
    (if _h : i = j then
      v
    else
      (entry_at rest i d)))

def array_fill (i : Int) (n : Int) (d : Value) (es : List ArrayEntryValue) : List Value :=
  (if _h : n ≤ i then
    List.nil
  else
    (List.cons (entry_at es i d) (array_fill (i + (1 : Int)) n d es)))
termination_by (n - i).toNat
decreasing_by omega

def array_get (vs : List Value) (i : Int) : Result Value :=
  (match vs with
  | List.nil =>
    Result.Stuck
  | (List.cons v rest) =>
    (if _h : i = (0 : Int) then
      (Result.Ok v)
    else
      (array_get rest (i - (1 : Int)))))

def array_set (vs : List Value) (i : Int) (v : Value) : Result (List Value) :=
  (match vs with
  | List.nil =>
    Result.Stuck
  | (List.cons w rest) =>
    (if _h : i = (0 : Int) then
      (Result.Ok (List.cons v rest))
    else
      (match (array_set rest (i - (1 : Int)) v) with
      | Result.Ok ws =>
        (Result.Ok (List.cons w ws))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))

def values_length (vs : List Value) : Int :=
  (match vs with
  | List.nil =>
    (0 : Int)
  | (List.cons _ rest) =>
    ((1 : Int) + (values_length rest)))

def int_max (vs : List Value) : Result Value :=
  (match vs with
  | (List.cons (Value.IntV x) List.nil) =>
    (Result.Ok (Value.IntV x))
  | (List.cons (Value.IntV x) rest) =>
    (match (int_max rest) with
    | Result.Ok m =>
      (match m with
      | (Value.IntV y) =>
        (Result.Ok (Value.IntV (if _h : x < y then
          y
        else
          x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | _ =>
    Result.Stuck)

mutual
def call (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  (if _h : fuel ≤ (0 : Int) then
    Result.OutOfFuel
  else
    (match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs f) with
      | Result.Ok fd =>
        (match fd with
        | (FunDef.FunDef _ tparams params _ _ body) =>
          (match (bind_all params vs) with
          | Result.Ok bs =>
            (eval O P guarded (fuel - (1 : Int)) (Env.Env (bind_types tparams tps tenv) bs) body)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))
termination_by (fuel.toNat, 0, 0)

def eval (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  match e with
  | (Expr.Assume pred body) =>
    (match (eval_bool O P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval O P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Variable x) =>
    (lookup_var (env_vars env) x)
  | (Expr.Let x value body) =>
    (match (eval O P guarded fuel env value) with
    | Result.Ok v =>
      (eval O P guarded fuel (env_bind env x v) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Application callee args) =>
    (match (eval O P guarded fuel env callee) with
    | Result.Ok f =>
      (match (eval_list O P guarded fuel env args) with
      | Result.Ok vs =>
        (apply O P guarded fuel f vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Lambda params body) =>
    (Result.Ok (Value.ClosureV params body (capture env e)))
  | (Expr.Forall params body) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.UninterpretedCall f tps args) =>
    (match (eval_list O P guarded fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps))) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (eval O P guarded (fuel - (1 : Int)) (Env.Env List.nil bs) body)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | Expr.Error =>
    Result.Stuck
  | (Expr.FunctionInvocation f tps args) =>
    (match (eval_list O P guarded fuel env args) with
    | Result.Ok vs =>
      (call O P guarded fuel f tps (env_types env) vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IfExpr cond thenn elze) =>
    (match (eval_bool O P guarded fuel env cond) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval O P guarded fuel env thenn)
      else
        (eval O P guarded fuel env elze))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.CharLiteral c) =>
    (Result.Ok (Value.CharV c))
  | (Expr.BVLiteral s w x) =>
    (Result.Ok (Value.BVV s w x))
  | (Expr.IntegerLiteral i) =>
    (Result.Ok (Value.IntV i))
  | (Expr.FractionLiteral n d) =>
    (real n d)
  | (Expr.FPLiteral e s x) =>
    (Result.Ok (Value.FPV e s (fp_canonical e s x)))
  | (Expr.BooleanLiteral b) =>
    (Result.Ok (Value.BoolV b))
  | (Expr.StringLiteral cs) =>
    (Result.Ok (Value.StringV cs))
  | Expr.UnitLiteral =>
    (Result.Ok Value.UnitV)
  | Expr.RoundNearestTiesToEven =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNE))
  | Expr.RoundNearestTiesToAway =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNA))
  | Expr.RoundTowardPositive =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTP))
  | Expr.RoundTowardNegative =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTN))
  | Expr.RoundTowardZero =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTZ))
  | (Expr.ADT c tps args) =>
    (match (eval_list O P guarded fuel env args) with
    | Result.Ok vs =>
      (construct O P guarded fuel env c tps vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IsConstructor adt c) =>
    (match (eval O P guarded fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV d _ _) =>
        (Result.Ok (Value.BoolV (decide (c = d))))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ADTSelector adt sel) =>
    (match (eval O P guarded fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV c _ vs) =>
        (match P with
        | (Program.Program _ cs _ _ _ _) =>
          (match (lookup_ctor cs c) with
          | Result.Ok k =>
            (match k with
            | (Constructor.Constructor _ _ fields) =>
              (select_field fields vs sel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Equals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (O.value_eq P fuel a b) with
        | Result.Ok same =>
          (Result.Ok (Value.BoolV same))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.And es) =>
    (eval_and O P guarded fuel env es)
  | (Expr.Or es) =>
    (eval_or O P guarded fuel env es)
  | (Expr.Implies lhs rhs) =>
    (match (eval_bool O P guarded fuel env lhs) with
    | Result.Ok a =>
      (if _h : a = true then
        (match (eval_bool O P guarded fuel env rhs) with
        | Result.Ok b =>
          (Result.Ok (Value.BoolV b))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok (Value.BoolV true)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Not expr) =>
    (match (eval_bool O P guarded fuel env expr) with
    | Result.Ok a =>
      (Result.Ok (Value.BoolV (!a)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringConcat lhs rhs) =>
    (match (eval_string O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_string O P guarded fuel env rhs) with
      | Result.Ok b =>
        (Result.Ok (Value.StringV (append_chars a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubString expr start end_) =>
    (match (eval_string O P guarded fuel env expr) with
    | Result.Ok cs =>
      (match (eval_int O P guarded fuel env start) with
      | Result.Ok b =>
        (match (eval_int O P guarded fuel env end_) with
        | Result.Ok c =>
          (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
            (Result.Ok (Value.StringV List.nil))
          else
            (Result.Ok (Value.StringV (take (c - b) (drop b cs)))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringLength expr) =>
    (match (eval_string O P guarded fuel env expr) with
    | Result.Ok cs =>
      (Result.Ok (Value.IntV (length cs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Plus lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_plus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Minus lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_minus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.UMinus expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (arith_neg a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Times lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_times a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Division lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_div a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Remainder lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_rem a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Modulo lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_mod a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessThan lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterThan lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessEquals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterEquals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNot expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAnd lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AndOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVOr lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.OrOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVXor lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.XorOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVShiftLeft lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAShiftRight lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVLShiftRight lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNarrowingCast expr w) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVWideningCast expr w) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVUnsignedToSigned expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV false w x) =>
        (Result.Ok (Value.BVV true w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVSignedToUnsigned expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV true w x) =>
        (Result.Ok (Value.BVV false w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVToInt expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.IntV (bv_int s w x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IntToBV w s expr) =>
    (match (eval_int O P guarded fuel env expr) with
    | Result.Ok i =>
      (Result.Ok (bv s w i))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPEquals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPEqRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAdd rm lhs rhs) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval O P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPAddOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPSub rm lhs rhs) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval O P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPSubOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPUMinus expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_neg e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFMA rm e1 e2 e3) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env e1) with
      | Result.Ok a =>
        (match (eval O P guarded fuel env e2) with
        | Result.Ok b =>
          (match (eval O P guarded fuel env e3) with
          | Result.Ok c =>
            (match a with
            | (Value.FPV e s x) =>
              (match b with
              | (Value.FPV e2 s2 y) =>
                (match c with
                | (Value.FPV e3 s3 z) =>
                  (if _h : ((e = e2) ∧ (s = s2)) ∧ ((e = e3) ∧ (s = s3)) then
                    (Result.Ok (Value.FPV e s (fp_fma m e s x y z)))
                  else
                    Result.Stuck)
                | _ =>
                  Result.Stuck)
              | _ =>
                Result.Stuck)
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMul rm lhs rhs) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval O P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPMulOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPDiv rm lhs rhs) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval O P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPDivOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAbs expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_abs e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMax lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMin lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPRound rm expr) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Sqrt rm expr) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPCast e s rm expr) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env expr) with
      | Result.Ok a =>
        (match (fp_cast m e s a) with
        | Result.Ok x =>
          (Result.Ok (Value.FPV e s x))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFromBinary e s expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV _ w x) =>
        (if _h : w = (e + s) then
          (Result.Ok (Value.FPV e s (fp_canonical e s x)))
        else
          Result.Stuck)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToBV w sg rm expr) =>
    (match (eval_rm O P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (let lo := (if _h : sg = true then
              ((0 : Int) - (pow2 (w - (1 : Int))))
            else
              (0 : Int))
          (let hi := (if _h : sg = true then
              ((pow2 (w - (1 : Int))) - (1 : Int))
            else
              ((pow2 w) - (1 : Int)))
          (Result.Ok (bv sg w (fp_to_int m e s x lo hi)))))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToReal expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
          Result.Stuck
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (real n d)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessThan lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterThan lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessEquals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterEquals lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsZero expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.ZeroClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsInfinite expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.InfiniteClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNaN expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NaNClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNegative expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NegativeClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsPositive expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.PositiveClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNormal expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsSubnormal expr) =>
    (match (eval O P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.SubnormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Tuple es) =>
    (match (eval_list O P guarded fuel env es) with
    | Result.Ok vs =>
      (Result.Ok (Value.TupleV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.TupleSelect tuple i) =>
    (match (eval O P guarded fuel env tuple) with
    | Result.Ok t =>
      (match t with
      | (Value.TupleV vs) =>
        (nth vs i)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteSet es base) =>
    (match (eval_list O P guarded fuel env es) with
    | Result.Ok vs =>
      (match (set_insert_all O P fuel List.nil vs) with
      | Result.Ok xs =>
        (Result.Ok (Value.SetV (O.resolve (env_types env) base) xs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetAdd set elem) =>
    (match (eval_set O P guarded fuel env set) with
    | Result.Ok s =>
      (match (eval O P guarded fuel env elem) with
      | Result.Ok v =>
        (match (set_insert O P fuel (set_elems s) v) with
        | Result.Ok ys =>
          (Result.Ok (set_with s ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ElementOfSet elem set) =>
    (match (eval O P guarded fuel env elem) with
    | Result.Ok v =>
      (match (eval_set O P guarded fuel env set) with
      | Result.Ok s =>
        (match (O.set_contains P fuel (set_elems s) v) with
        | Result.Ok in_ =>
          (Result.Ok (Value.BoolV in_))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubsetOf lhs rhs) =>
    (match (eval_set O P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set O P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (O.subset P fuel (set_elems s) (set_elems u)) with
        | Result.Ok sub =>
          (Result.Ok (Value.BoolV sub))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetIntersection lhs rhs) =>
    (match (eval_set O P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set O P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) true) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetUnion lhs rhs) =>
    (match (eval_set O P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set O P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_insert_all O P fuel (set_elems s) (set_elems u)) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetDifference lhs rhs) =>
    (match (eval_set O P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set O P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) false) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteBag es base) =>
    (match (eval_bag_entries O P guarded fuel env List.nil es) with
    | Result.Ok xs =>
      (Result.Ok (Value.BagV (O.resolve (env_types env) base) xs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagAdd bag elem) =>
    (match (eval_bag O P guarded fuel env bag) with
    | Result.Ok b =>
      (match (eval O P guarded fuel env elem) with
      | Result.Ok v =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (match (bag_set O P fuel (bag_entries b) v (n + (1 : Int))) with
          | Result.Ok ys =>
            (Result.Ok (bag_with b ys))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MultiplicityInBag elem bag) =>
    (match (eval O P guarded fuel env elem) with
    | Result.Ok v =>
      (match (eval_bag O P guarded fuel env bag) with
      | Result.Ok b =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (Result.Ok (Value.IntV n))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagIntersection lhs rhs) =>
    (match (eval_bag O P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag O P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.IntersectionOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagUnion lhs rhs) =>
    (match (eval_bag O P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag O P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_add_all O P fuel (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagDifference lhs rhs) =>
    (match (eval_bag O P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag O P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.DifferenceOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteMap pairs default kt vt) =>
    (match (eval_map_entries O P guarded fuel env List.nil pairs) with
    | Result.Ok xs =>
      (match (eval O P guarded fuel env default) with
      | Result.Ok d =>
        (Result.Ok (Value.MapV (O.resolve (env_types env) kt) (O.resolve (env_types env) vt) xs d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapApply map key) =>
    (match (eval O P guarded fuel env map) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env key) with
      | Result.Ok k =>
        (match m with
        | (Value.MapV _ _ xs d) =>
          (O.map_get P fuel xs k d)
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapUpdated map key value) =>
    (match (eval O P guarded fuel env map) with
    | Result.Ok m =>
      (match (eval O P guarded fuel env key) with
      | Result.Ok k =>
        (match (eval O P guarded fuel env value) with
        | Result.Ok v =>
          (match m with
          | (Value.MapV kt vt xs d) =>
            (match (map_put O P fuel xs k v) with
            | Result.Ok ys =>
              (Result.Ok (Value.MapV kt vt ys d))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapMerge mask map1 map2) =>
    (match (eval_set O P guarded fuel env mask) with
    | Result.Ok ks =>
      (match (eval O P guarded fuel env map1) with
      | Result.Ok m1 =>
        (match (eval O P guarded fuel env map2) with
        | Result.Ok m2 =>
          (match m1 with
          | (Value.MapV _ _ xs d1) =>
            (match m2 with
            | (Value.MapV kt vt ys d2) =>
              (match (map_without O P fuel ys (set_elems ks)) with
              | Result.Ok rest =>
                (match (map_take O P fuel rest (set_elems ks) xs d1) with
                | Result.Ok zs =>
                  (Result.Ok (Value.MapV kt vt zs d2))
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.PropAnd exprs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropOr exprs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropImplies lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropNot expr) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropEquals lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropIf cond thenn elze) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropAssume pred body) =>
    (if _h : guarded = true then
      (if _h : (O.assumption_holds P (capture env pred) pred) = true then
        (eval O P guarded fuel env body)
      else
        (if _h : (O.assumption_fails P (capture env pred) pred) = true then
          Result.Stuck
        else
          Result.OutOfFuel))
    else
      (eval O P guarded fuel env body))
  | (Expr.ExtEquals lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtElementOfSet elem set) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtSubsetOf lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | Expr.NoTree =>
    Result.Stuck
  | (Expr.Choose res tps args tpe pred) =>
    (match (eval_list O P guarded fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is res (erase_all (O.resolve_all (env_types env) tps))) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (match (eval O P guarded (fuel - (1 : Int)) (Env.Env List.nil bs) body) with
                | Result.Ok v =>
                  (match (eval_bool O P guarded fuel (env_bind env res v) pred) with
                  | Result.Ok b =>
                    (if _h : b = true then
                      (Result.Ok v)
                    else
                      Result.Stuck)
                  | Result.Stuck => Result.Stuck
                  | Result.OutOfFuel => Result.OutOfFuel)
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Require pred body) =>
    (match (eval_bool O P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval O P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Annotated body) =>
    (eval O P guarded fuel env body)
  | (Expr.Ensuring body res post) =>
    (match (eval O P guarded fuel env body) with
    | Result.Ok v =>
      (match (eval_bool O P guarded fuel (env_bind env res v) post) with
      | Result.Ok b =>
        (if _h : b = true then
          (Result.Ok v)
        else
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Assert pred body) =>
    (match (eval_bool O P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval O P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MatchExpr scrutinee cases) =>
    (match (eval O P guarded fuel env scrutinee) with
    | Result.Ok v =>
      (eval_cases O P guarded fuel env v cases Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Passes in_ out cases) =>
    (match (eval O P guarded fuel env out) with
    | Result.Ok o =>
      (match (eval O P guarded fuel env in_) with
      | Result.Ok v =>
        (match (eval_cases O P guarded fuel env v cases (Result.Ok o)) with
        | Result.Ok r =>
          (match (O.value_eq P fuel o r) with
          | Result.Ok same =>
            (Result.Ok (Value.BoolV same))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMDivision lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (if _h : (zero_divisor b) = true then
          Result.Stuck
        else
          (match a with
          | (Value.IntV x) =>
            (match b with
            | (Value.IntV y) =>
              (Result.Ok (Value.IntV (tdiv x y)))
            | _ =>
              Result.Stuck)
          | _ =>
            (arith_div a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMRemainder lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (if _h : (zero_divisor b) = true then
          Result.Stuck
        else
          (match a with
          | (Value.IntV x) =>
            (match b with
            | (Value.IntV y) =>
              (Result.Ok (Value.IntV (trem x y)))
            | _ =>
              Result.Stuck)
          | _ =>
            (arith_rem a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMShiftLeft lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMAShiftRight lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMLShiftRight lhs rhs) =>
    (match (eval O P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval O P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteArray elems) =>
    (match (eval_list O P guarded fuel env elems) with
    | Result.Ok vs =>
      (Result.Ok (Value.ArrayV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LargeArray elems default size) =>
    (match (eval_entries O P guarded fuel env elems) with
    | Result.Ok es =>
      (match (eval O P guarded fuel env default) with
      | Result.Ok d =>
        (match (eval_index O P guarded fuel env size) with
        | Result.Ok n =>
          (if _h : n < (0 : Int) then
            Result.Stuck
          else
            (Result.Ok (Value.ArrayV (array_fill (0 : Int) n d es))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArraySelect array index) =>
    (match (eval_array O P guarded fuel env array) with
    | Result.Ok vs =>
      (match (eval_index O P guarded fuel env index) with
      | Result.Ok i =>
        (array_get vs i)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArrayUpdated array index value) =>
    (match (eval_array O P guarded fuel env array) with
    | Result.Ok vs =>
      (match (eval_index O P guarded fuel env index) with
      | Result.Ok i =>
        (match (eval O P guarded fuel env value) with
        | Result.Ok v =>
          (match (array_set vs i v) with
          | Result.Ok ws =>
            (Result.Ok (Value.ArrayV ws))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArrayLength array) =>
    (match (eval_array O P guarded fuel env array) with
    | Result.Ok vs =>
      (Result.Ok (bv true (32 : Int) (values_length vs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Decreases body) =>
    (eval O P guarded fuel env body)
  | (Expr.Max exprs) =>
    (match (eval_list O P guarded fuel env exprs) with
    | Result.Ok vs =>
      (int_max vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SizedADT c tps args size) =>
    (match (eval_list O P guarded fuel env args) with
    | Result.Ok vs =>
      (match (eval O P guarded fuel env size) with
      | Result.Ok n =>
        (construct O P guarded fuel env c tps vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 0)

def eval_list (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result (List Value) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons e rest) =>
    (match (eval O P guarded fuel env e) with
    | Result.Ok v =>
      (match (eval_list O P guarded fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons v vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_int (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.IntV i) =>
      (Result.Ok i)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bool (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BoolV b) =>
      (Result.Ok b)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def construct (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) : Result Value :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (lookup_ctor cs c) with
    | Result.Ok k =>
      (match k with
      | (Constructor.Constructor _ s _) =>
        (match (lookup_sort ss s) with
        | Result.Ok srt =>
          (match srt with
          | (ADTSort.Sort _ _ Option.none _) =>
            (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
          | (ADTSort.Sort _ _ (Option.some inv) _) =>
            (match (call O P guarded fuel inv tps (env_types env) (List.cons (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) List.nil)) with
            | Result.Ok holds =>
              (match holds with
              | (Value.BoolV true) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | (Value.PropV _ _) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, 0, 1)

def eval_and (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV true))
  | (List.cons e rest) =>
    (match (eval_bool O P guarded fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_and O P guarded fuel env rest)
      else
        (Result.Ok (Value.BoolV false)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_or (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV false))
  | (List.cons e rest) =>
    (match (eval_bool O P guarded fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (Result.Ok (Value.BoolV true))
      else
        (eval_or O P guarded fuel env rest))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def apply (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (f : Value) (vs : List Value) : Result Value :=
  (match f with
  | (Value.ClosureV params body (Env.Env tys vars)) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (match (bind_all (param_ids params) vs) with
      | Result.Ok bs =>
        (eval O P guarded (fuel - (1 : Int)) (Env.Env tys (append_env bs vars)) body)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
  | _ =>
    Result.Stuck)
termination_by (fuel.toNat, 0, 0)

def eval_rm (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result RoundingMode :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.RoundingModeV rm) =>
      (Result.Ok rm)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_string (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result (List Int) :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.StringV cs) =>
      (Result.Ok cs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_set (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.SetV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bag (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BagV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bag_entries (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List BagEntry) (es : List ExprPair) : Result (List BagEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k c) rest) =>
    (match (eval O P guarded fuel env k) with
    | Result.Ok v =>
      (match (eval_int O P guarded fuel env c) with
      | Result.Ok n =>
        (match (bag_set O P fuel acc v n) with
        | Result.Ok acc2 =>
          (eval_bag_entries O P guarded fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_map_entries (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List MapEntry) (es : List ExprPair) : Result (List MapEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k v) rest) =>
    (match (eval O P guarded fuel env k) with
    | Result.Ok kv =>
      (match (eval O P guarded fuel env v) with
      | Result.Ok vv =>
        (match (map_put O P fuel acc kv vv) with
        | Result.Ok acc2 =>
          (eval_map_entries O P guarded fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_cases (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (cases : List MatchCase) (none : Result Value) : Result Value :=
  (match cases with
  | List.nil =>
    none
  | (List.cons (MatchCase.MatchCase pat guard rhs) rest) =>
    (match (match_pattern O P guarded fuel env v pat) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (eval_cases O P guarded fuel env v rest none)
      | (Option.some bs) =>
        (match env with
        | (Env.Env tys vars) =>
          (let inner := (Env.Env tys (append_env bs vars))
          (match guard with
          | Option.none =>
            (eval O P guarded fuel inner rhs)
          | (Option.some g) =>
            (match (eval_bool O P guarded fuel inner g) with
            | Result.Ok b =>
              (if _h : b = true then
                (eval O P guarded fuel inner rhs)
              else
                (eval_cases O P guarded fuel env v rest none))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)))))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf cases, 0)

def match_pattern (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (p : Pattern) : Result (Option (List Binding)) :=
  (match p with
  | (Pattern.WildcardPattern b) =>
    (Result.Ok (Option.some (bind_binder b v List.nil)))
  | (Pattern.ADTPattern b c subs) =>
    (match v with
    | (Value.ADTV d _ vs) =>
      (if _h : c = d then
        (match (match_patterns O P guarded fuel env vs subs) with
        | Result.Ok m =>
          (Result.Ok (add_binder b v m))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok Option.none))
    | _ =>
      Result.Stuck)
  | (Pattern.TuplePattern b subs) =>
    (match v with
    | (Value.TupleV vs) =>
      (match (match_patterns O P guarded fuel env vs subs) with
      | Result.Ok m =>
        (Result.Ok (add_binder b v m))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | _ =>
      Result.Stuck)
  | (Pattern.LiteralPattern b lit) =>
    (match (eval O P guarded fuel env lit) with
    | Result.Ok l =>
      (match (O.value_eq P fuel v l) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok (Option.some (bind_binder b v List.nil)))
        else
          (Result.Ok Option.none))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.AlternativePattern b subs) =>
    (match (match_any O P guarded fuel env v subs) with
    | Result.Ok any =>
      (if _h : any = true then
        (Result.Ok (Option.some (bind_binder b v List.nil)))
      else
        (Result.Ok Option.none))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.RefinementPattern under x pred) =>
    (match (match_pattern O P guarded fuel env v under) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (Result.Ok Option.none)
      | (Option.some bs) =>
        (match (eval_bool O P guarded fuel (env_bind env x v) pred) with
        | Result.Ok b =>
          (if _h : b = true then
            (Result.Ok (Option.some bs))
          else
            (Result.Ok Option.none))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.UnapplyPattern b recs f tps is_empty is_empty_tps get get_tps subs) =>
    (match (eval_list O P guarded fuel env recs) with
    | Result.Ok rs =>
      (match (call O P guarded fuel f tps (env_types env) (append_values rs (List.cons v List.nil))) with
      | Result.Ok u =>
        (match (call O P guarded fuel is_empty is_empty_tps (env_types env) (List.cons u List.nil)) with
        | Result.Ok e =>
          (match e with
          | (Value.BoolV true) =>
            (Result.Ok Option.none)
          | (Value.BoolV false) =>
            (match (call O P guarded fuel get get_tps (env_types env) (List.cons u List.nil)) with
            | Result.Ok g =>
              (match (match_patterns O P guarded fuel env (unapplied g (patterns_length subs)) subs) with
              | Result.Ok m =>
                (Result.Ok (add_binder b v m))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf p, 0)

def match_any (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (ps : List Pattern) : Result Bool :=
  (match ps with
  | List.nil =>
    (Result.Ok false)
  | (List.cons p rest) =>
    (match (match_pattern O P guarded fuel env v p) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (match_any O P guarded fuel env v rest)
      | (Option.some _) =>
        (Result.Ok true))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf ps, 0)

def match_patterns (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (vs : List Value) (ps : List Pattern) : Result (Option (List Binding)) :=
  (match ps with
  | List.nil =>
    (match vs with
    | List.nil =>
      (Result.Ok (Option.some List.nil))
    | _ =>
      Result.Stuck)
  | (List.cons p rest) =>
    (match vs with
    | List.nil =>
      Result.Stuck
    | (List.cons v others) =>
      (match (match_pattern O P guarded fuel env v p) with
      | Result.Ok m =>
        (match m with
        | Option.none =>
          (Result.Ok Option.none)
        | (Option.some bs) =>
          (match (match_patterns O P guarded fuel env others rest) with
          | Result.Ok n =>
            (match n with
            | Option.none =>
              (Result.Ok Option.none)
            | (Option.some cs) =>
              (Result.Ok (Option.some (append_env bs cs))))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))
termination_by (fuel.toNat, sizeOf ps, 0)

def eval_array (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result (List Value) :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok a =>
    (match a with
    | (Value.ArrayV vs) =>
      (Result.Ok vs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_index (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (eval O P guarded fuel env e) with
  | Result.Ok a =>
    (match a with
    | (Value.BVV s w x) =>
      (Result.Ok (bv_int s w x))
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_entries (O : Oracle) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List ArrayEntry) : Result (List ArrayEntryValue) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (ArrayEntry.ArrayEntry i e) rest) =>
    (match (eval O P guarded fuel env e) with
    | Result.Ok v =>
      (match (eval_entries O P guarded fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons (ArrayEntryValue.ArrayEntryValue i v) vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)
end

def sort_equality (P : Program) (c : Id) : Option Id :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (lookup_ctor cs c) with
    | (Result.Ok (Constructor.Constructor _ s _)) =>
      (match (lookup_sort ss s) with
      | (Result.Ok (ADTSort.Sort _ _ _ eq)) =>
        eq
      | _ =>
        Option.none)
    | _ =>
      Option.none))

def valid_chars (cs : List Int) : Bool :=
  (match cs with
  | List.nil =>
    true
  | (List.cons c rest) =>
    (((decide ((0 : Int) ≤ c)) && (decide (c ≤ (196607 : Int)))) && (valid_chars rest)))

def prim_has_type (v : Value) (t : Ty) : Bool :=
  (match t with
  | Ty.IntegerType =>
    (match v with
    | (Value.IntV _) =>
      true
    | _ =>
      false)
  | Ty.BooleanType =>
    (match v with
    | (Value.BoolV _) =>
      true
    | _ =>
      false)
  | Ty.UnitType =>
    (match v with
    | Value.UnitV =>
      true
    | _ =>
      false)
  | Ty.CharType =>
    (match v with
    | (Value.CharV c) =>
      ((decide ((0 : Int) ≤ c)) && (decide (c < (65536 : Int))))
    | _ =>
      false)
  | Ty.RealType =>
    (match v with
    | (Value.RealV n d) =>
      ((decide ((0 : Int) < d)) && (decide ((gcd (abs n) d) = (1 : Int))))
    | _ =>
      false)
  | Ty.StringType =>
    (match v with
    | (Value.StringV cs) =>
      (valid_chars cs)
    | _ =>
      false)
  | (Ty.BVType s w) =>
    (match v with
    | (Value.BVV s2 w2 x) =>
      (((decide (s = s2)) && (decide (w = w2))) && ((decide ((0 : Int) ≤ x)) && (decide (x < (pow2 w)))))
    | _ =>
      false)
  | (Ty.FPType e s) =>
    (match v with
    | (Value.FPV e2 s2 x) =>
      (((decide (e = e2)) && (decide (s = s2))) && (((decide ((0 : Int) ≤ x)) && (decide (x < (pow2 (e + s))))) && (decide (x = (fp_canonical e s x)))))
    | _ =>
      false)
  | Ty.RoundingModeType =>
    (match v with
    | (Value.RoundingModeV _) =>
      true
    | _ =>
      false)
  | _ =>
    false)

def param_types (ps : List Param) : List Ty :=
  (match ps with
  | List.nil =>
    List.nil
  | (List.cons (Param.Param _ t) rest) =>
    (List.cons t (param_types rest)))

def distinct_values (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) : Result Bool :=
  (match xs with
  | List.nil =>
    (Result.Ok true)
  | (List.cons x rest) =>
    (if _h : (has_closure x) = true then
      (distinct_values O P fuel rest)
    else
      (match (O.set_contains P fuel rest x) with
      | Result.Ok in_ =>
        (if _h : in_ = true then
          (Result.Ok false)
        else
          (distinct_values O P fuel rest))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))

def bag_elems (xs : List BagEntry) : List Value :=
  (match xs with
  | List.nil =>
    List.nil
  | (List.cons (BagEntry.BagEntry x _) rest) =>
    (List.cons x (bag_elems rest)))

def map_keys (xs : List MapEntry) : List Value :=
  (match xs with
  | List.nil =>
    List.nil
  | (List.cons (MapEntry.MapEntry k _) rest) =>
    (List.cons k (map_keys rest)))

def scalar_type (t : Ty) : Bool :=
  (match t with
  | Ty.IntegerType =>
    true
  | Ty.BooleanType =>
    true
  | Ty.UnitType =>
    true
  | Ty.CharType =>
    true
  | Ty.RealType =>
    true
  | Ty.StringType =>
    true
  | (Ty.BVType _ _) =>
    true
  | (Ty.FPType _ _) =>
    true
  | Ty.RoundingModeType =>
    true
  | _ =>
    false)

def scalar_1 (a : Option Ty) : Option Ty :=
  (match a with
  | (Option.some t) =>
    (if _h : (scalar_type t) = true then
      (Option.some t)
    else
      Option.none)
  | Option.none =>
    Option.none)

def scalar_2 (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some t) =>
    (match b with
    | (Option.some u) =>
      (if _h : ((scalar_type t) = true) ∧ (u = t) then
        (Option.some t)
      else
        Option.none)
    | Option.none =>
      Option.none)
  | Option.none =>
    Option.none)

def is_type (u : Ty) (a : Option Ty) : Bool :=
  (match a with
  | (Option.some t) =>
    (decide (t = u))
  | Option.none =>
    false)

def is_some_type (a : Option Ty) : Bool :=
  (match a with
  | (Option.some _) =>
    true
  | Option.none =>
    false)

def erase_type (a : Option Ty) : Option Ty :=
  (match a with
  | (Option.some t) =>
    (Option.some (erase t))
  | Option.none =>
    Option.none)

def ctx_type (ctx : List Param) (x : Id) : Option Ty :=
  (match ctx with
  | List.nil =>
    Option.none
  | (List.cons (Param.Param y t) rest) =>
    (if _h : x = y then
      (Option.some t)
    else
      (ctx_type rest x)))

def zip_params (xs : List Id) (ts : List Ty) : List Param :=
  (match xs with
  | List.nil =>
    List.nil
  | (List.cons x rest) =>
    (match ts with
    | List.nil =>
      List.nil
    | (List.cons t more) =>
      (List.cons (Param.Param x t) (zip_params rest more))))

def append_params (ps : List Param) (qs : List Param) : List Param :=
  (match ps with
  | List.nil =>
    qs
  | (List.cons p rest) =>
    (List.cons p (append_params rest qs)))

mutual
def subst_type (s : List Param) (t : Ty) : Ty :=
  match t with
  | Ty.IntegerType =>
    Ty.IntegerType
  | Ty.BooleanType =>
    Ty.BooleanType
  | Ty.UnitType =>
    Ty.UnitType
  | Ty.CharType =>
    Ty.CharType
  | Ty.RealType =>
    Ty.RealType
  | Ty.StringType =>
    Ty.StringType
  | (Ty.BVType sg w) =>
    (Ty.BVType sg w)
  | (Ty.FPType ex m) =>
    (Ty.FPType ex m)
  | Ty.RoundingModeType =>
    Ty.RoundingModeType
  | (Ty.TypeParameter x) =>
    (match (ctx_type s x) with
    | (Option.some u) =>
      u
    | Option.none =>
      (Ty.TypeParameter x))
  | (Ty.TupleType ts) =>
    (Ty.TupleType (subst_types s ts))
  | (Ty.SetType u) =>
    (Ty.SetType (subst_type s u))
  | (Ty.BagType u) =>
    (Ty.BagType (subst_type s u))
  | (Ty.MapType u w) =>
    (Ty.MapType (subst_type s u) (subst_type s w))
  | (Ty.FunctionType ts u) =>
    (Ty.FunctionType (subst_types s ts) (subst_type s u))
  | (Ty.ADTType srt ts) =>
    (Ty.ADTType srt (subst_types s ts))
  | (Ty.RefinementType _ u _) =>
    (subst_type s u)
  | Ty.PropType =>
    Ty.PropType
  | (Ty.PiType ps u) =>
    (Ty.FunctionType (subst_params s ps) (subst_type s u))
  | (Ty.SigmaType ps u) =>
    (Ty.TupleType (append_types (subst_params s ps) (List.cons (subst_type s u) List.nil)))
  | (Ty.ArrayType base) =>
    (Ty.ArrayType (subst_type s base))

def subst_types (s : List Param) (ts : List Ty) : List Ty :=
  (match ts with
  | List.nil =>
    List.nil
  | (List.cons t rest) =>
    (List.cons (subst_type s t) (subst_types s rest)))

def subst_params (s : List Param) (ps : List Param) : List Ty :=
  (match ps with
  | List.nil =>
    List.nil
  | (List.cons (Param.Param _ t) rest) =>
    (List.cons (subst_type s t) (subst_params s rest)))
end

def ctor_sort (cs : List Constructor) (c : Id) : Option Id :=
  (match (lookup_ctor cs c) with
  | (Result.Ok (Constructor.Constructor _ s _)) =>
    (Option.some s)
  | _ =>
    Option.none)

def field_types (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) : Option (List Ty) :=
  (match (lookup_ctor cs c) with
  | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
    (match (lookup_sort ss s) with
    | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
      (if _h : s2 = s then
        (Option.some (subst_types (zip_params tparams tps) (param_types fields)))
      else
        Option.none)
    | _ =>
      Option.none)
  | _ =>
    Option.none)

def field_type (sel : Id) (fs : List Param) : Option Ty :=
  (match fs with
  | List.nil =>
    Option.none
  | (List.cons (Param.Param f t) rest) =>
    (if _h : f = sel then
      (Option.some t)
    else
      (field_type sel rest)))

def selector_types (cs : List Constructor) (s : Id) (sub : List Param) (sel : Id) : List Ty :=
  (match cs with
  | List.nil =>
    List.nil
  | (List.cons (Constructor.Constructor _ s2 fs) rest) =>
    (if _h : s2 = s then
      (match (field_type sel fs) with
      | (Option.some t) =>
        (List.cons (erase (subst_type sub t)) (selector_types rest s sub sel))
      | Option.none =>
        (selector_types rest s sub sel))
    else
      (selector_types rest s sub sel)))

def all_same_type (t : Ty) (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    true
  | (List.cons u rest) =>
    ((decide (u = t)) && (all_same_type t rest)))

def selector_type (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (sel : Id) : Option Ty :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
    (match (selector_types cs s (zip_params tparams tps) sel) with
    | (List.cons t rest) =>
      (if _h : (all_same_type t rest) = true then
        (Option.some t)
      else
        Option.none)
    | List.nil =>
      Option.none)
  | _ =>
    Option.none)

def sort_has_equality (ss : List ADTSort) (s : Id) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ _ _ eq)) =>
    (match eq with
    | (Option.some _) =>
      true
    | Option.none =>
      false)
  | _ =>
    false)

def ids_fit (xs : List Id) (ts : List Ty) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons _ rest) =>
    (match ts with
    | List.nil =>
      false
    | (List.cons _ more) =>
      (ids_fit rest more)))

def sort_arity_fits (ss : List ADTSort) (s : Id) (tps : List Ty) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
    (ids_fit tparams tps)
  | _ =>
    false)

mutual
def eq_type (ss : List ADTSort) (es : List Id) (vs : List Id) (t : Ty) : Bool :=
  (match t with
  | Ty.IntegerType =>
    true
  | Ty.BooleanType =>
    true
  | Ty.UnitType =>
    true
  | Ty.CharType =>
    true
  | Ty.RealType =>
    true
  | Ty.StringType =>
    true
  | (Ty.BVType _ _) =>
    true
  | (Ty.FPType _ _) =>
    true
  | Ty.RoundingModeType =>
    true
  | (Ty.TypeParameter x) =>
    (mem_id x vs)
  | (Ty.TupleType ts) =>
    (eq_types ss es vs ts)
  | (Ty.SetType u) =>
    (eq_type ss es vs u)
  | (Ty.BagType u) =>
    (eq_type ss es vs u)
  | (Ty.MapType u w) =>
    ((eq_type ss es vs u) && (eq_type ss es vs w))
  | (Ty.ADTType s tps) =>
    ((sort_has_equality ss s) || (((mem_id s es) && (sort_arity_fits ss s tps)) && (eq_types ss es vs tps)))
  | _ =>
    false)

def eq_types (ss : List ADTSort) (es : List Id) (vs : List Id) (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    true
  | (List.cons t rest) =>
    ((eq_type ss es vs t) && (eq_types ss es vs rest)))
end

def all_eq_types (ss : List ADTSort) (es : List Id) (vs : List Id) (ts : List Ty) : Bool :=
  (eq_types ss es vs ts)

def ctors_fields_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (s : Id) (tparams : List Id) : Bool :=
  (match cs with
  | List.nil =>
    true
  | (List.cons (Constructor.Constructor _ s2 fs) rest) =>
    (((!(decide (s2 = s))) || (all_eq_types ss es tparams (param_types fs))) && (ctors_fields_eq rest ss es s tparams)))

def sort_fields_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (s : Id) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
    (ctors_fields_eq cs ss es s tparams)
  | _ =>
    false)

def filter_fields_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (xs : List Id) : List Id :=
  (match xs with
  | List.nil =>
    List.nil
  | (List.cons x rest) =>
    (if _h : (sort_fields_eq cs ss es x) = true then
      (List.cons x (filter_fields_eq cs ss es rest))
    else
      (filter_fields_eq cs ss es rest)))

def all_fields_eq (cs : List Constructor) (ss : List ADTSort) (es : List Id) (xs : List Id) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons x rest) =>
    ((sort_fields_eq cs ss es x) && (all_fields_eq cs ss es rest)))

def eq_sorts_iter (cs : List Constructor) (ss : List ADTSort) (k : Int) (es : List Id) : List Id :=
  (if _h : k ≤ (0 : Int) then
    es
  else
    (eq_sorts_iter cs ss (k - (1 : Int)) (filter_fields_eq cs ss es es)))
termination_by k.toNat
decreasing_by omega

def sort_ids (ss : List ADTSort) : List Id :=
  (match ss with
  | List.nil =>
    List.nil
  | (List.cons (ADTSort.Sort s _ _ _) rest) =>
    (List.cons s (sort_ids rest)))

def sort_count (ss : List ADTSort) : Int :=
  (match ss with
  | List.nil =>
    (0 : Int)
  | (List.cons _ rest) =>
    ((1 : Int) + (sort_count rest)))

def eq_sorts (cs : List Constructor) (ss : List ADTSort) : List Id :=
  (let es := (eq_sorts_iter cs ss ((sort_count ss) + (1 : Int)) (sort_ids ss))
  (if _h : (all_fields_eq cs ss es es) = true then
    es
  else
    List.nil))

def find_instance (gt : List Instance) (g : Id) (tps : List Ty) : Option Instance :=
  (match gt with
  | List.nil =>
    Option.none
  | (List.cons i rest) =>
    (match i with
    | (Instance.Instance h us _ _) =>
      (if _h : (h = g) ∧ ((erase_all us) = tps) then
        (Option.some i)
      else
        (find_instance rest g tps))))

def invariant_ok (ss : List ADTSort) (gt : List Instance) (s : Id) (tps : List Ty) : Bool :=
  (match (lookup_sort ss s) with
  | (Result.Ok (ADTSort.Sort _ _ inv _)) =>
    (match inv with
    | Option.none =>
      true
    | (Option.some f) =>
      (match (find_instance gt f tps) with
      | (Option.some (Instance.Instance _ _ ts r)) =>
        ((decide ((erase r) = Ty.BooleanType)) && (decide ((erase_all ts) = (List.cons (Ty.ADTType s tps) List.nil))))
      | Option.none =>
        false))
  | _ =>
    false)

def is_error (e : Expr) : Bool :=
  (match e with
  | Expr.Error =>
    true
  | _ =>
    false)

def ctx_vars (ctx : List Param) (e : Expr) : Bool :=
  (decide (∀ (z : Id), ((!(occurs_free z e)) || (is_some_type (ctx_type ctx z))) = true))

def eq_vars (cs : List Constructor) (ss : List ADTSort) (ctx : List Param) (e : Expr) : Bool :=
  (decide (∀ (z : Id), ((!(occurs_free z e)) || (match (ctx_type ctx z) with
    | (Option.some t) =>
      (eq_type ss (eq_sorts cs ss) List.nil t)
    | Option.none =>
      false)) = true))

def all_boolean (ts : List Ty) : Bool :=
  (match ts with
  | List.nil =>
    true
  | (List.cons t rest) =>
    ((decide (t = Ty.BooleanType)) && (all_boolean rest)))

def map_tuple_type (a : Option (List Ty)) : Option Ty :=
  (match a with
  | (Option.some ts) =>
    (Option.some (Ty.TupleType ts))
  | Option.none =>
    Option.none)

def type_at (ts : List Ty) (i : Int) : Option Ty :=
  (match ts with
  | List.nil =>
    Option.none
  | (List.cons t rest) =>
    (if _h : i = (1 : Int) then
      (Option.some t)
    else
      (type_at rest (i - (1 : Int)))))

def boolean_of (a : Option Ty) : Option Ty :=
  (match a with
  | (Option.some _) =>
    (Option.some Ty.BooleanType)
  | Option.none =>
    Option.none)

def set_op_type (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some (Ty.SetType t)) =>
    (match b with
    | (Option.some (Ty.SetType u)) =>
      (if _h : u = t then
        (Option.some (Ty.SetType t))
      else
        Option.none)
    | _ =>
      Option.none)
  | _ =>
    Option.none)

def bag_op_type (a : Option Ty) (b : Option Ty) : Option Ty :=
  (match a with
  | (Option.some (Ty.BagType t)) =>
    (match b with
    | (Option.some (Ty.BagType u)) =>
      (if _h : u = t then
        (Option.some (Ty.BagType t))
      else
        Option.none)
    | _ =>
      Option.none)
  | _ =>
    Option.none)

mutual
def type_of (P : Program) (gt : List Instance) (sub : List Param) (ctx : List Param) (e : Expr) : Option Ty :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match e with
    | (Expr.IntegerLiteral _) =>
      (Option.some Ty.IntegerType)
    | (Expr.BooleanLiteral _) =>
      (Option.some Ty.BooleanType)
    | Expr.UnitLiteral =>
      (Option.some Ty.UnitType)
    | (Expr.Variable x) =>
      (erase_type (ctx_type ctx x))
    | (Expr.Let y v b) =>
      (match (type_of P gt sub ctx v) with
      | (Option.some t) =>
        (type_of P gt sub (List.cons (Param.Param y t) ctx) b)
      | Option.none =>
        Option.none)
    | (Expr.IfExpr c t f) =>
      (if _h : (is_type Ty.BooleanType (type_of P gt sub ctx c)) = true then
        (if _h : (is_error t) = true then
          (type_of P gt sub ctx f)
        else
          (if _h : (is_error f) = true then
            (type_of P gt sub ctx t)
          else
            (match (type_of P gt sub ctx t) with
            | (Option.some a) =>
              (match (type_of P gt sub ctx f) with
              | (Option.some b) =>
                (if _h : a = b then
                  (Option.some a)
                else
                  Option.none)
              | Option.none =>
                Option.none)
            | Option.none =>
              Option.none)))
      else
        Option.none)
    | (Expr.Assume p b) =>
      (if _h : (is_type Ty.BooleanType (type_of P gt sub ctx p)) = true then
        (type_of P gt sub ctx b)
      else
        Option.none)
    | (Expr.And es) =>
      (match (type_of_list P gt sub ctx es) with
      | (Option.some ts) =>
        (if _h : (all_boolean ts) = true then
          (Option.some Ty.BooleanType)
        else
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.Or es) =>
      (match (type_of_list P gt sub ctx es) with
      | (Option.some ts) =>
        (if _h : (all_boolean ts) = true then
          (Option.some Ty.BooleanType)
        else
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.ADTSelector a sel) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.ADTType s tps)) =>
        (selector_type cs ss s tps sel)
      | _ =>
        Option.none)
    | (Expr.CharLiteral _) =>
      (Option.some Ty.CharType)
    | (Expr.BVLiteral sg w _) =>
      (Option.some (Ty.BVType sg w))
    | (Expr.FractionLiteral _ _) =>
      (Option.some Ty.RealType)
    | (Expr.FPLiteral ex m _) =>
      (Option.some (Ty.FPType ex m))
    | (Expr.StringLiteral _) =>
      (Option.some Ty.StringType)
    | Expr.RoundNearestTiesToEven =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundNearestTiesToAway =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardPositive =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardNegative =>
      (Option.some Ty.RoundingModeType)
    | Expr.RoundTowardZero =>
      (Option.some Ty.RoundingModeType)
    | (Expr.Plus a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.Minus a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.Times a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.Division a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.Remainder a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.Modulo a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVAnd a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVOr a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVXor a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVShiftLeft a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVAShiftRight a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BVLShiftRight a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.FPMax a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.FPMin a b) =>
      (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.UMinus a) =>
      (scalar_1 (type_of P gt sub ctx a))
    | (Expr.BVNot a) =>
      (scalar_1 (type_of P gt sub ctx a))
    | (Expr.FPUMinus a) =>
      (scalar_1 (type_of P gt sub ctx a))
    | (Expr.FPAbs a) =>
      (scalar_1 (type_of P gt sub ctx a))
    | (Expr.LessThan a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.LessEquals a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.GreaterThan a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.GreaterEquals a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPEquals a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPLessThan a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPGreaterThan a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPLessEquals a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPGreaterEquals a b) =>
      (boolean_of (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b)))
    | (Expr.FPIsZero a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsInfinite a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsNaN a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsNegative a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsPositive a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsNormal a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.FPIsSubnormal a) =>
      (boolean_of (scalar_1 (type_of P gt sub ctx a)))
    | (Expr.BVNarrowingCast a w) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BVType sg _)) =>
        (Option.some (Ty.BVType sg w))
      | _ =>
        Option.none)
    | (Expr.BVWideningCast a w) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BVType sg _)) =>
        (Option.some (Ty.BVType sg w))
      | _ =>
        Option.none)
    | (Expr.BVUnsignedToSigned a) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BVType _ w)) =>
        (Option.some (Ty.BVType true w))
      | _ =>
        Option.none)
    | (Expr.BVSignedToUnsigned a) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BVType _ w)) =>
        (Option.some (Ty.BVType false w))
      | _ =>
        Option.none)
    | (Expr.BVToInt a) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BVType _ _)) =>
        (Option.some Ty.IntegerType)
      | _ =>
        Option.none)
    | (Expr.IntToBV w sg a) =>
      (if _h : (is_type Ty.IntegerType (type_of P gt sub ctx a)) = true then
        (Option.some (Ty.BVType sg w))
      else
        Option.none)
    | (Expr.StringConcat a b) =>
      (if _h : ((is_type Ty.StringType (type_of P gt sub ctx a)) = true) ∧ ((is_type Ty.StringType (type_of P gt sub ctx b)) = true) then
        (Option.some Ty.StringType)
      else
        Option.none)
    | (Expr.SubString a b c) =>
      (if _h : (((is_type Ty.StringType (type_of P gt sub ctx a)) = true) ∧ ((is_type Ty.IntegerType (type_of P gt sub ctx b)) = true)) ∧ ((is_type Ty.IntegerType (type_of P gt sub ctx c)) = true) then
        (Option.some Ty.StringType)
      else
        Option.none)
    | (Expr.StringLength a) =>
      (if _h : (is_type Ty.StringType (type_of P gt sub ctx a)) = true then
        (Option.some Ty.IntegerType)
      else
        Option.none)
    | (Expr.FPAdd r a b) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPSub r a b) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPMul r a b) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPDiv r a b) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPFMA r a b c) =>
      (if _h : ((is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true) ∧ ((is_some_type (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx c))) = true) then
        (scalar_2 (type_of P gt sub ctx a) (type_of P gt sub ctx b))
      else
        Option.none)
    | (Expr.FPRound r a) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_1 (type_of P gt sub ctx a))
      else
        Option.none)
    | (Expr.Sqrt r a) =>
      (if _h : (is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true then
        (scalar_1 (type_of P gt sub ctx a))
      else
        Option.none)
    | (Expr.FPCast ex m r a) =>
      (if _h : ((is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true) ∧ ((is_some_type (scalar_1 (type_of P gt sub ctx a))) = true) then
        (Option.some (Ty.FPType ex m))
      else
        Option.none)
    | (Expr.FPFromBinary ex m a) =>
      (if _h : (is_some_type (scalar_1 (type_of P gt sub ctx a))) = true then
        (Option.some (Ty.FPType ex m))
      else
        Option.none)
    | (Expr.FPToBV w sg r a) =>
      (if _h : ((is_type Ty.RoundingModeType (type_of P gt sub ctx r)) = true) ∧ ((is_some_type (scalar_1 (type_of P gt sub ctx a))) = true) then
        (Option.some (Ty.BVType sg w))
      else
        Option.none)
    | (Expr.FPToReal a) =>
      (if _h : (is_some_type (scalar_1 (type_of P gt sub ctx a))) = true then
        (Option.some Ty.RealType)
      else
        Option.none)
    | (Expr.Implies a b) =>
      (if _h : ((is_type Ty.BooleanType (type_of P gt sub ctx a)) = true) ∧ ((is_type Ty.BooleanType (type_of P gt sub ctx b)) = true) then
        (Option.some Ty.BooleanType)
      else
        Option.none)
    | (Expr.Equals a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some t) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : u = t then
            (Option.some Ty.BooleanType)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.Not a) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some Ty.BooleanType) =>
        (Option.some Ty.BooleanType)
      | _ =>
        Option.none)
    | (Expr.Tuple es) =>
      (map_tuple_type (type_of_list P gt sub ctx es))
    | (Expr.TupleSelect t i) =>
      (match (type_of P gt sub ctx t) with
      | (Option.some (Ty.TupleType ts)) =>
        (if _h : (1 : Int) ≤ i then
          (type_at ts i)
        else
          Option.none)
      | _ =>
        Option.none)
    | (Expr.ADT c tps args) =>
      (let tps2 := (erase_all (subst_types sub tps))
      (match (ctor_sort cs c) with
      | (Option.some s) =>
        (match (field_types cs ss s tps2 c) with
        | (Option.some fs) =>
          (match (type_of_list P gt sub ctx args) with
          | (Option.some ats) =>
            (if _h : (((invariant_ok ss gt s tps2) = true) ∧ (ats = (erase_all fs))) ∧ ((¬ ((sort_has_equality ss s) = true)) ∨ ((eq_types ss (eq_sorts cs ss) List.nil fs) = true)) then
              (Option.some (Ty.ADTType s tps2))
            else
              Option.none)
          | Option.none =>
            Option.none)
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none))
    | (Expr.IsConstructor a _) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.ADTType _ _)) =>
        (Option.some Ty.BooleanType)
      | _ =>
        Option.none)
    | (Expr.Lambda ps b) =>
      (let ts := (subst_types sub (param_types ps))
      (match (type_of P gt sub (append_params (zip_params (param_ids ps) (erase_all ts)) ctx) b) with
      | (Option.some u) =>
        (Option.some (Ty.FunctionType (erase_all ts) u))
      | Option.none =>
        Option.none))
    | (Expr.Application f args) =>
      (match (type_of P gt sub ctx f) with
      | (Option.some (Ty.FunctionType ts u)) =>
        (match (type_of_list P gt sub ctx args) with
        | (Option.some ats) =>
          (if _h : ats = ts then
            (Option.some u)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.FunctionInvocation g tps args) =>
      (match (find_instance gt g (erase_all (subst_types sub tps))) with
      | (Option.some (Instance.Instance _ _ ts u)) =>
        (match (type_of_list P gt sub ctx args) with
        | (Option.some ats) =>
          (if _h : ats = (erase_all ts) then
            (Option.some (erase u))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.FiniteSet es base) =>
      (let t := (erase (subst_type sub base))
      (match (type_of_list P gt sub ctx es) with
      | (Option.some ats) =>
        (if _h : (all_same_type t ats) = true then
          (Option.some (Ty.SetType t))
        else
          Option.none)
      | Option.none =>
        Option.none))
    | (Expr.SetAdd a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.SetType t)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : u = t then
            (Option.some (Ty.SetType t))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.ElementOfSet a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some u) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some (Ty.SetType t)) =>
          (if _h : u = t then
            (Option.some Ty.BooleanType)
          else
            Option.none)
        | _ =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.SubsetOf a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.SetType t)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some (Ty.SetType u)) =>
          (if _h : u = t then
            (Option.some Ty.BooleanType)
          else
            Option.none)
        | _ =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.SetIntersection a b) =>
      (set_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.SetUnion a b) =>
      (set_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.SetDifference a b) =>
      (set_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.FiniteBag es base) =>
      (let t := (erase (subst_type sub base))
      (if _h : (type_of_pairs P gt sub ctx t Ty.IntegerType es) = true then
        (Option.some (Ty.BagType t))
      else
        Option.none))
    | (Expr.BagAdd a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.BagType t)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some u) =>
          (if _h : u = t then
            (Option.some (Ty.BagType t))
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MultiplicityInBag a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some u) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some (Ty.BagType t)) =>
          (if _h : u = t then
            (Option.some Ty.IntegerType)
          else
            Option.none)
        | _ =>
          Option.none)
      | Option.none =>
        Option.none)
    | (Expr.BagIntersection a b) =>
      (bag_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BagUnion a b) =>
      (bag_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.BagDifference a b) =>
      (bag_op_type (type_of P gt sub ctx a) (type_of P gt sub ctx b))
    | (Expr.FiniteMap es d kt vt) =>
      (let k := (erase (subst_type sub kt))
      (let v := (erase (subst_type sub vt))
      (match (type_of P gt sub ctx d) with
      | (Option.some v2) =>
        (if _h : ((type_of_pairs P gt sub ctx k v es) = true) ∧ (v2 = v) then
          (Option.some (Ty.MapType k v))
        else
          Option.none)
      | Option.none =>
        Option.none)))
    | (Expr.MapApply a b) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.MapType k v)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some k2) =>
          (if _h : k2 = k then
            (Option.some v)
          else
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MapUpdated a b c) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.MapType k v)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some k2) =>
          (match (type_of P gt sub ctx c) with
          | (Option.some v2) =>
            (if _h : (k2 = k) ∧ (v2 = v) then
              (Option.some (Ty.MapType k v))
            else
              Option.none)
          | Option.none =>
            Option.none)
        | Option.none =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.MapMerge a b c) =>
      (match (type_of P gt sub ctx a) with
      | (Option.some (Ty.SetType k0)) =>
        (match (type_of P gt sub ctx b) with
        | (Option.some (Ty.MapType k v)) =>
          (match (type_of P gt sub ctx c) with
          | (Option.some (Ty.MapType k2 v2)) =>
            (if _h : ((k0 = k) ∧ (k2 = k)) ∧ (v2 = v) then
              (Option.some (Ty.MapType k v))
            else
              Option.none)
          | _ =>
            Option.none)
        | _ =>
          Option.none)
      | _ =>
        Option.none)
    | (Expr.PropAnd _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropOr _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropImplies _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropNot _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropEquals _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropIf _ _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.Forall _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtEquals _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtElementOfSet _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.ExtSubsetOf _ _) =>
      (if _h : (ctx_vars ctx e) = true then
        (Option.some Ty.PropType)
      else
        Option.none)
    | (Expr.PropAssume p b) =>
      (if _h : (eq_vars cs ss ctx p) = true then
        (type_of P gt sub ctx b)
      else
        Option.none)
    | _ =>
      Option.none))

def type_of_list (P : Program) (gt : List Instance) (sub : List Param) (ctx : List Param) (es : List Expr) : Option (List Ty) :=
  (match es with
  | List.nil =>
    (Option.some List.nil)
  | (List.cons e rest) =>
    (match (type_of P gt sub ctx e) with
    | (Option.some t) =>
      (match (type_of_list P gt sub ctx rest) with
      | (Option.some ts) =>
        (Option.some (List.cons t ts))
      | Option.none =>
        Option.none)
    | Option.none =>
      Option.none))

def type_of_pairs (P : Program) (gt : List Instance) (sub : List Param) (ctx : List Param) (k : Ty) (v : Ty) (es : List ExprPair) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons (ExprPair.ExprPair a b) rest) =>
    (((is_type k (type_of P gt sub ctx a)) && (is_type v (type_of P gt sub ctx b))) && (type_of_pairs P gt sub ctx k v rest)))
end

def ids_fit_exactly (xs : List Id) (ts : List Ty) : Bool :=
  (match xs with
  | List.nil =>
    (match ts with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons _ rest) =>
    (match ts with
    | List.nil =>
      false
    | (List.cons _ more) =>
      (ids_fit_exactly rest more)))

def instances_ok (P : Program) (gt : List Instance) (insts : List Instance) : Bool :=
  (match insts with
  | List.nil =>
    true
  | (List.cons (Instance.Instance g tps ts u) rest) =>
    ((match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs g) with
      | (Result.Ok (FunDef.FunDef _ tparams ids pts r body)) =>
        (let sub := (zip_params tparams tps)
        (((ids_fit_exactly ids ts) && ((decide ((erase_all ts) = (erase_all (subst_types sub pts)))) && (decide ((erase u) = (erase (subst_type sub r)))))) && (is_type (erase u) (type_of P gt sub (zip_params ids ts) body))))
      | _ =>
        false)) && (instances_ok P gt rest)))

def env_subst (O : Oracle) (tys : List TypeBinding) : List Param :=
  (match tys with
  | List.nil =>
    List.nil
  | (List.cons (TypeBinding.TypeBinding x u uenv) rest) =>
    (List.cons (Param.Param x (O.resolve uenv u)) (env_subst O rest)))

mutual
def value_type (O : Oracle) (P : Program) (gt : List Instance) (v : Value) : Option Ty :=
  match v with
  | (Value.IntV _) =>
    (Option.some Ty.IntegerType)
  | (Value.BoolV _) =>
    (Option.some Ty.BooleanType)
  | Value.UnitV =>
    (Option.some Ty.UnitType)
  | (Value.CharV _) =>
    (Option.some Ty.CharType)
  | (Value.RealV _ _) =>
    (Option.some Ty.RealType)
  | (Value.StringV _) =>
    (Option.some Ty.StringType)
  | (Value.BVV sg w _) =>
    (Option.some (Ty.BVType sg w))
  | (Value.FPV ex m _) =>
    (Option.some (Ty.FPType ex m))
  | (Value.RoundingModeV _) =>
    (Option.some Ty.RoundingModeType)
  | (Value.TupleV xs) =>
    (map_tuple_type (value_types O P gt xs))
  | (Value.ClosureV ps b env) =>
    (match env with
    | (Env.Env tys vars) =>
      (let sub := (env_subst O tys)
      (let ts := (subst_types sub (param_types ps))
      (match (captured_ctx O P gt (Expr.Lambda ps b) List.nil vars) with
      | (Option.some ctx) =>
        (match (type_of P gt sub (append_params (zip_params (param_ids ps) (erase_all ts)) ctx) b) with
        | (Option.some u) =>
          (Option.some (Ty.FunctionType (erase_all ts) u))
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none))))
  | (Value.SetV t _) =>
    (Option.some (Ty.SetType (erase t)))
  | (Value.BagV t _) =>
    (Option.some (Ty.BagType (erase t)))
  | (Value.MapV k t _ _) =>
    (Option.some (Ty.MapType (erase k) (erase t)))
  | (Value.ADTV c tps _) =>
    (match P with
    | (Program.Program _ cs _ _ _ _) =>
      (match (ctor_sort cs c) with
      | (Option.some s) =>
        (Option.some (Ty.ADTType s tps))
      | Option.none =>
        Option.none))
  | (Value.PropV _ _) =>
    (Option.some Ty.PropType)
  | (Value.ArrayV _) =>
    Option.none

def value_types (O : Oracle) (P : Program) (gt : List Instance) (vs : List Value) : Option (List Ty) :=
  (match vs with
  | List.nil =>
    (Option.some List.nil)
  | (List.cons v rest) =>
    (match (value_type O P gt v) with
    | (Option.some t) =>
      (match (value_types O P gt rest) with
      | (Option.some ts) =>
        (Option.some (List.cons t ts))
      | Option.none =>
        Option.none)
    | Option.none =>
      Option.none))

def captured_ctx (O : Oracle) (P : Program) (gt : List Instance) (e : Expr) (seen : List Id) (bs : List Binding) : Option (List Param) :=
  (match bs with
  | List.nil =>
    (Option.some List.nil)
  | (List.cons (Binding.Binding x v) rest) =>
    (if _h : ((occurs_free x e) = true) ∧ (¬ ((mem_id x seen) = true)) then
      (match (value_type O P gt v) with
      | (Option.some t) =>
        (match (captured_ctx O P gt e (List.cons x seen) rest) with
        | (Option.some ctx) =>
          (Option.some (List.cons (Param.Param x t) ctx))
        | Option.none =>
          Option.none)
      | Option.none =>
        Option.none)
    else
      (captured_ctx O P gt e (List.cons x seen) rest)))
end

def base_value (t : Ty) (v : Value) : Bool :=
  (match t with
  | Ty.IntegerType =>
    (match v with
    | (Value.IntV _) =>
      true
    | _ =>
      false)
  | Ty.BooleanType =>
    (match v with
    | (Value.BoolV _) =>
      true
    | _ =>
      false)
  | Ty.UnitType =>
    (match v with
    | Value.UnitV =>
      true
    | _ =>
      false)
  | Ty.CharType =>
    (match v with
    | (Value.CharV _) =>
      true
    | _ =>
      false)
  | Ty.RealType =>
    (match v with
    | (Value.RealV _ _) =>
      true
    | _ =>
      false)
  | Ty.StringType =>
    (match v with
    | (Value.StringV _) =>
      true
    | _ =>
      false)
  | Ty.RoundingModeType =>
    (match v with
    | (Value.RoundingModeV _) =>
      true
    | _ =>
      false)
  | (Ty.TypeParameter _) =>
    (match v with
    | (Value.IntV _) =>
      true
    | _ =>
      false)
  | (Ty.BVType sg w) =>
    (match v with
    | (Value.BVV sg2 w2 _) =>
      ((decide (sg = sg2)) && (decide (w = w2)))
    | _ =>
      false)
  | (Ty.FPType ex m) =>
    (match v with
    | (Value.FPV ex2 m2 _) =>
      ((decide (ex = ex2)) && (decide (m = m2)))
    | _ =>
      false)
  | _ =>
    false)

mutual
def value_checks (O : Oracle) (P : Program) (gt : List Instance) (t : Ty) (v : Value) : Bool :=
  (match t with
  | (Ty.TupleType ts) =>
    (match v with
    | (Value.TupleV xs) =>
      (values_check O P gt ts xs)
    | _ =>
      false)
  | (Ty.ADTType s tps) =>
    (match v with
    | (Value.ADTV c _ xs) =>
      (match P with
      | (Program.Program _ cs ss _ _ _) =>
        (match (field_types cs ss s tps c) with
        | (Option.some fs) =>
          (values_check O P gt (erase_all fs) xs)
        | Option.none =>
          false))
    | _ =>
      false)
  | Ty.PropType =>
    (match v with
    | (Value.PropV e (Env.Env _ vars)) =>
      (match (captured_ctx O P gt e List.nil vars) with
      | (Option.some ctx) =>
        ((ctx_vars ctx e) && (captured_check O P gt e List.nil vars))
      | Option.none =>
        false)
    | _ =>
      false)
  | (Ty.SetType u) =>
    (match v with
    | (Value.SetV _ xs) =>
      (all_check O P gt u xs)
    | _ =>
      false)
  | (Ty.BagType u) =>
    (match v with
    | (Value.BagV _ xs) =>
      (bag_check O P gt u xs)
    | _ =>
      false)
  | (Ty.MapType k w) =>
    (match v with
    | (Value.MapV _ _ xs d) =>
      ((map_check O P gt k w xs) && (value_checks O P gt w d))
    | _ =>
      false)
  | (Ty.RefinementType _ u _) =>
    (value_checks O P gt u v)
  | (Ty.FunctionType ts u) =>
    (match v with
    | (Value.ClosureV ps b (Env.Env tys vars)) =>
      (match (value_type O P gt v) with
      | (Option.some ft) =>
        ((decide ((erase ft) = (erase t))) && (captured_check O P gt (Expr.Lambda ps b) List.nil vars))
      | Option.none =>
        false)
    | _ =>
      false)
  | _ =>
    (base_value t v))
termination_by (sizeOf v, sizeOf t)

def values_check (O : Oracle) (P : Program) (gt : List Instance) (ts : List Ty) (vs : List Value) : Bool :=
  (match ts with
  | List.nil =>
    (match vs with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons t rest) =>
    (match vs with
    | List.nil =>
      false
    | (List.cons v more) =>
      ((value_checks O P gt t v) && (values_check O P gt rest more))))
termination_by (sizeOf vs, 0)

def all_check (O : Oracle) (P : Program) (gt : List Instance) (t : Ty) (vs : List Value) : Bool :=
  (match vs with
  | List.nil =>
    true
  | (List.cons v rest) =>
    ((value_checks O P gt t v) && (all_check O P gt t rest)))
termination_by (sizeOf vs, 0)

def bag_check (O : Oracle) (P : Program) (gt : List Instance) (t : Ty) (xs : List BagEntry) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons (BagEntry.BagEntry v _) rest) =>
    ((value_checks O P gt t v) && (bag_check O P gt t rest)))
termination_by (sizeOf xs, 0)

def map_check (O : Oracle) (P : Program) (gt : List Instance) (k : Ty) (w : Ty) (xs : List MapEntry) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons (MapEntry.MapEntry a b) rest) =>
    (((value_checks O P gt k a) && (value_checks O P gt w b)) && (map_check O P gt k w rest)))
termination_by (sizeOf xs, 0)

def captured_check (O : Oracle) (P : Program) (gt : List Instance) (e : Expr) (seen : List Id) (bs : List Binding) : Bool :=
  (match bs with
  | List.nil =>
    true
  | (List.cons (Binding.Binding x v) rest) =>
    (if _h : ((occurs_free x e) = true) ∧ (¬ ((mem_id x seen) = true)) then
      ((match (value_type O P gt v) with
      | (Option.some t) =>
        (value_checks O P gt (erase t) v)
      | Option.none =>
        false) && (captured_check O P gt e (List.cons x seen) rest))
    else
      (captured_check O P gt e (List.cons x seen) rest)))
termination_by (sizeOf bs, 0)
end

def admissible (O : Oracle) (P : Program) (t : Ty) (v : Value) : Bool :=
  (decide (∃ (gt : List Instance), ((instances_ok P gt gt) && (value_checks O P gt (erase t) v)) = true))

def append_pairs (xs : List IdPair) (ys : List IdPair) : List IdPair :=
  (match xs with
  | List.nil =>
    ys
  | (List.cons x rest) =>
    (List.cons x (append_pairs rest ys)))

def join_pairs (a : Option (List IdPair)) (b : Option (List IdPair)) : Option (List IdPair) :=
  (match a with
  | Option.none =>
    Option.none
  | (Option.some xs) =>
    (match b with
    | Option.none =>
      Option.none
    | (Option.some ys) =>
      (Option.some (append_pairs xs ys))))

def bound (tys : List TypeBinding) (t : Ty) : Bool :=
  (match t with
  | (Ty.TypeParameter x) =>
    (match (lookup_type tys x) with
    | Option.none =>
      false
    | _ =>
      true)
  | _ =>
    false)

def forget_pairs (p : Option (List IdPair)) : Option (List IdPair) :=
  (match p with
  | Option.none =>
    Option.none
  | (Option.some _) =>
    (Option.some List.nil))

def closed_pairs (p : Option (List IdPair)) : Option (List IdPair) :=
  (match p with
  | (Option.some List.nil) =>
    (Option.some List.nil)
  | _ =>
    Option.none)

def pairs_if (c : Bool) : Option (List IdPair) :=
  (if _h : c = true then
    (Option.some List.nil)
  else
    Option.none)

def pair_var (rho : List IdPair) (x : Id) (y : Id) : Option (List IdPair) :=
  (match rho with
  | List.nil =>
    (Option.some (List.cons (IdPair.IdPair x y) List.nil))
  | (List.cons (IdPair.IdPair a b) rest) =>
    (if _h : x = a then
      (pairs_if (decide (y = b)))
    else
      (if _h : y = b then
        Option.none
      else
        (pair_var rest x y))))

def bind_pairs (ps : List Param) (qs : List Param) (rho : List IdPair) : List IdPair :=
  (match ps with
  | List.nil =>
    rho
  | (List.cons (Param.Param x _) ps2) =>
    (match qs with
    | List.nil =>
      rho
    | (List.cons (Param.Param y _) qs2) =>
      (List.cons (IdPair.IdPair x y) (bind_pairs ps2 qs2 rho))))

def pair_binder (b : Option Id) (c : Option Id) (rho : List IdPair) : List IdPair :=
  (match b with
  | (Option.some x) =>
    (match c with
    | (Option.some y) =>
      (List.cons (IdPair.IdPair x y) rho)
    | _ =>
      rho)
  | _ =>
    rho)

mutual
def binder_pairs (p : Pattern) (q : Pattern) (rho : List IdPair) : List IdPair :=
  (match p with
  | (Pattern.WildcardPattern b) =>
    (match q with
    | (Pattern.WildcardPattern c) =>
      (pair_binder b c rho)
    | _ =>
      rho)
  | (Pattern.ADTPattern b _ subs) =>
    (match q with
    | (Pattern.ADTPattern c _ subs2) =>
      (pair_binder b c (binders_pairs subs subs2 rho))
    | _ =>
      rho)
  | (Pattern.TuplePattern b subs) =>
    (match q with
    | (Pattern.TuplePattern c subs2) =>
      (pair_binder b c (binders_pairs subs subs2 rho))
    | _ =>
      rho)
  | (Pattern.LiteralPattern b _) =>
    (match q with
    | (Pattern.LiteralPattern c _) =>
      (pair_binder b c rho)
    | _ =>
      rho)
  | (Pattern.AlternativePattern b _) =>
    (match q with
    | (Pattern.AlternativePattern c _) =>
      (pair_binder b c rho)
    | _ =>
      rho)
  | (Pattern.RefinementPattern under _ _) =>
    (match q with
    | (Pattern.RefinementPattern under2 _ _) =>
      (binder_pairs under under2 rho)
    | _ =>
      rho)
  | (Pattern.UnapplyPattern b _ _ _ _ _ _ _ subs) =>
    (match q with
    | (Pattern.UnapplyPattern c _ _ _ _ _ _ _ subs2) =>
      (pair_binder b c (binders_pairs subs subs2 rho))
    | _ =>
      rho))

def binders_pairs (ps : List Pattern) (qs : List Pattern) (rho : List IdPair) : List IdPair :=
  (match ps with
  | (List.cons p ps2) =>
    (match qs with
    | (List.cons q qs2) =>
      (binder_pairs p q (binders_pairs ps2 qs2 rho))
    | _ =>
      rho)
  | _ =>
    rho)
end

def same_binder (b : Option Id) (c : Option Id) : Bool :=
  (match b with
  | Option.none =>
    (match c with
    | Option.none =>
      true
    | _ =>
      false)
  | (Option.some _) =>
    (match c with
    | (Option.some _) =>
      true
    | _ =>
      false))

def bind_pairs_seq (ps : List Param) (qs : List Param) (rho : List IdPair) : List IdPair :=
  (match ps with
  | List.nil =>
    rho
  | (List.cons (Param.Param x _) ps2) =>
    (match qs with
    | List.nil =>
      rho
    | (List.cons (Param.Param y _) qs2) =>
      (bind_pairs_seq ps2 qs2 (List.cons (IdPair.IdPair x y) rho))))

mutual
def pair_expr (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (e : Expr) (f : Expr) : Option (List IdPair) :=
  match e with
  | (Expr.Assume pred1 body1) =>
    (match f with
    | (Expr.Assume pred2 body2) =>
      (join_pairs (pair_expr tys1 tys2 rho pred1 pred2) (pair_expr tys1 tys2 rho body1 body2))
    | _ =>
      Option.none)
  | (Expr.Variable id1) =>
    (match f with
    | (Expr.Variable id2) =>
      (pair_var rho id1 id2)
    | _ =>
      Option.none)
  | (Expr.Let id1 value1 body1) =>
    (match f with
    | (Expr.Let id2 value2 body2) =>
      (join_pairs (pair_expr tys1 tys2 rho value1 value2) (pair_expr tys1 tys2 (List.cons (IdPair.IdPair id1 id2) rho) body1 body2))
    | _ =>
      Option.none)
  | (Expr.Application callee1 args1) =>
    (match f with
    | (Expr.Application callee2 args2) =>
      (join_pairs (pair_expr tys1 tys2 rho callee1 callee2) (pair_exprs tys1 tys2 rho args1 args2))
    | _ =>
      Option.none)
  | (Expr.Lambda params1 body1) =>
    (match f with
    | (Expr.Lambda params2 body2) =>
      (join_pairs (pair_params tys1 tys2 rho params1 params2) (pair_expr tys1 tys2 (bind_pairs params1 params2 rho) body1 body2))
    | _ =>
      Option.none)
  | (Expr.Forall params1 body1) =>
    (match f with
    | (Expr.Forall params2 body2) =>
      (join_pairs (pair_params tys1 tys2 rho params1 params2) (pair_expr tys1 tys2 (bind_pairs params1 params2 rho) body1 body2))
    | _ =>
      Option.none)
  | (Expr.UninterpretedCall id1 tps1 args1) =>
    (match f with
    | (Expr.UninterpretedCall id2 tps2 args2) =>
      (join_pairs (pairs_if (decide (id1 = id2))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (pair_exprs tys1 tys2 rho args1 args2)))
    | _ =>
      Option.none)
  | Expr.Error =>
    (match f with
    | Expr.Error =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Expr.FunctionInvocation id1 tps1 args1) =>
    (match f with
    | (Expr.FunctionInvocation id2 tps2 args2) =>
      (join_pairs (pairs_if (decide (id1 = id2))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (pair_exprs tys1 tys2 rho args1 args2)))
    | _ =>
      Option.none)
  | (Expr.IfExpr cond1 thenn1 elze1) =>
    (match f with
    | (Expr.IfExpr cond2 thenn2 elze2) =>
      (join_pairs (pair_expr tys1 tys2 rho cond1 cond2) (join_pairs (pair_expr tys1 tys2 rho thenn1 thenn2) (pair_expr tys1 tys2 rho elze1 elze2)))
    | _ =>
      Option.none)
  | (Expr.CharLiteral code1) =>
    (match f with
    | (Expr.CharLiteral code2) =>
      (pairs_if (decide (code1 = code2)))
    | _ =>
      Option.none)
  | (Expr.BVLiteral signed1 width1 bits1) =>
    (match f with
    | (Expr.BVLiteral signed2 width2 bits2) =>
      (join_pairs (pairs_if (decide (signed1 = signed2))) (join_pairs (pairs_if (decide (width1 = width2))) (pairs_if (decide (bits1 = bits2)))))
    | _ =>
      Option.none)
  | (Expr.IntegerLiteral value1) =>
    (match f with
    | (Expr.IntegerLiteral value2) =>
      (pairs_if (decide (value1 = value2)))
    | _ =>
      Option.none)
  | (Expr.FractionLiteral num1 den1) =>
    (match f with
    | (Expr.FractionLiteral num2 den2) =>
      (join_pairs (pairs_if (decide (num1 = num2))) (pairs_if (decide (den1 = den2))))
    | _ =>
      Option.none)
  | (Expr.FPLiteral exponent1 significand1 bits1) =>
    (match f with
    | (Expr.FPLiteral exponent2 significand2 bits2) =>
      (join_pairs (pairs_if (decide (exponent1 = exponent2))) (join_pairs (pairs_if (decide (significand1 = significand2))) (pairs_if (decide (bits1 = bits2)))))
    | _ =>
      Option.none)
  | (Expr.BooleanLiteral value1) =>
    (match f with
    | (Expr.BooleanLiteral value2) =>
      (pairs_if (decide (value1 = value2)))
    | _ =>
      Option.none)
  | (Expr.StringLiteral chars1) =>
    (match f with
    | (Expr.StringLiteral chars2) =>
      (pairs_if (decide (chars1 = chars2)))
    | _ =>
      Option.none)
  | Expr.UnitLiteral =>
    (match f with
    | Expr.UnitLiteral =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Expr.RoundNearestTiesToEven =>
    (match f with
    | Expr.RoundNearestTiesToEven =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Expr.RoundNearestTiesToAway =>
    (match f with
    | Expr.RoundNearestTiesToAway =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Expr.RoundTowardPositive =>
    (match f with
    | Expr.RoundTowardPositive =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Expr.RoundTowardNegative =>
    (match f with
    | Expr.RoundTowardNegative =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Expr.RoundTowardZero =>
    (match f with
    | Expr.RoundTowardZero =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Expr.ADT id1 tps1 args1) =>
    (match f with
    | (Expr.ADT id2 tps2 args2) =>
      (join_pairs (pairs_if (decide (id1 = id2))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (pair_exprs tys1 tys2 rho args1 args2)))
    | _ =>
      Option.none)
  | (Expr.IsConstructor expr1 id1) =>
    (match f with
    | (Expr.IsConstructor expr2 id2) =>
      (join_pairs (pair_expr tys1 tys2 rho expr1 expr2) (pairs_if (decide (id1 = id2))))
    | _ =>
      Option.none)
  | (Expr.ADTSelector adt1 selector1) =>
    (match f with
    | (Expr.ADTSelector adt2 selector2) =>
      (join_pairs (pair_expr tys1 tys2 rho adt1 adt2) (pairs_if (decide (selector1 = selector2))))
    | _ =>
      Option.none)
  | (Expr.Equals lhs1 rhs1) =>
    (match f with
    | (Expr.Equals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.And exprs1) =>
    (match f with
    | (Expr.And exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.Or exprs1) =>
    (match f with
    | (Expr.Or exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.Implies lhs1 rhs1) =>
    (match f with
    | (Expr.Implies lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.Not expr1) =>
    (match f with
    | (Expr.Not expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.StringConcat lhs1 rhs1) =>
    (match f with
    | (Expr.StringConcat lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.SubString expr1 start1 end1) =>
    (match f with
    | (Expr.SubString expr2 start2 end2) =>
      (join_pairs (pair_expr tys1 tys2 rho expr1 expr2) (join_pairs (pair_expr tys1 tys2 rho start1 start2) (pair_expr tys1 tys2 rho end1 end2)))
    | _ =>
      Option.none)
  | (Expr.StringLength expr1) =>
    (match f with
    | (Expr.StringLength expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.Plus lhs1 rhs1) =>
    (match f with
    | (Expr.Plus lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.Minus lhs1 rhs1) =>
    (match f with
    | (Expr.Minus lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.UMinus expr1) =>
    (match f with
    | (Expr.UMinus expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.Times lhs1 rhs1) =>
    (match f with
    | (Expr.Times lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.Division lhs1 rhs1) =>
    (match f with
    | (Expr.Division lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.Remainder lhs1 rhs1) =>
    (match f with
    | (Expr.Remainder lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.Modulo lhs1 rhs1) =>
    (match f with
    | (Expr.Modulo lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.LessThan lhs1 rhs1) =>
    (match f with
    | (Expr.LessThan lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.GreaterThan lhs1 rhs1) =>
    (match f with
    | (Expr.GreaterThan lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.LessEquals lhs1 rhs1) =>
    (match f with
    | (Expr.LessEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.GreaterEquals lhs1 rhs1) =>
    (match f with
    | (Expr.GreaterEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVNot expr1) =>
    (match f with
    | (Expr.BVNot expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.BVAnd lhs1 rhs1) =>
    (match f with
    | (Expr.BVAnd lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVOr lhs1 rhs1) =>
    (match f with
    | (Expr.BVOr lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVXor lhs1 rhs1) =>
    (match f with
    | (Expr.BVXor lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVShiftLeft lhs1 rhs1) =>
    (match f with
    | (Expr.BVShiftLeft lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVAShiftRight lhs1 rhs1) =>
    (match f with
    | (Expr.BVAShiftRight lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVLShiftRight lhs1 rhs1) =>
    (match f with
    | (Expr.BVLShiftRight lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BVNarrowingCast expr1 width1) =>
    (match f with
    | (Expr.BVNarrowingCast expr2 width2) =>
      (join_pairs (pair_expr tys1 tys2 rho expr1 expr2) (pairs_if (decide (width1 = width2))))
    | _ =>
      Option.none)
  | (Expr.BVWideningCast expr1 width1) =>
    (match f with
    | (Expr.BVWideningCast expr2 width2) =>
      (join_pairs (pair_expr tys1 tys2 rho expr1 expr2) (pairs_if (decide (width1 = width2))))
    | _ =>
      Option.none)
  | (Expr.BVUnsignedToSigned expr1) =>
    (match f with
    | (Expr.BVUnsignedToSigned expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.BVSignedToUnsigned expr1) =>
    (match f with
    | (Expr.BVSignedToUnsigned expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.BVToInt expr1) =>
    (match f with
    | (Expr.BVToInt expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.IntToBV width1 signed1 expr1) =>
    (match f with
    | (Expr.IntToBV width2 signed2 expr2) =>
      (join_pairs (pairs_if (decide (width1 = width2))) (join_pairs (pairs_if (decide (signed1 = signed2))) (pair_expr tys1 tys2 rho expr1 expr2)))
    | _ =>
      Option.none)
  | (Expr.FPEquals lhs1 rhs1) =>
    (match f with
    | (Expr.FPEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPAdd rm1 lhs1 rhs1) =>
    (match f with
    | (Expr.FPAdd rm2 lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2)))
    | _ =>
      Option.none)
  | (Expr.FPSub rm1 lhs1 rhs1) =>
    (match f with
    | (Expr.FPSub rm2 lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2)))
    | _ =>
      Option.none)
  | (Expr.FPUMinus expr1) =>
    (match f with
    | (Expr.FPUMinus expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPFMA rm1 e11 e21 e31) =>
    (match f with
    | (Expr.FPFMA rm2 e12 e22 e32) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (join_pairs (pair_expr tys1 tys2 rho e11 e12) (join_pairs (pair_expr tys1 tys2 rho e21 e22) (pair_expr tys1 tys2 rho e31 e32))))
    | _ =>
      Option.none)
  | (Expr.FPMul rm1 lhs1 rhs1) =>
    (match f with
    | (Expr.FPMul rm2 lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2)))
    | _ =>
      Option.none)
  | (Expr.FPDiv rm1 lhs1 rhs1) =>
    (match f with
    | (Expr.FPDiv rm2 lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2)))
    | _ =>
      Option.none)
  | (Expr.FPAbs expr1) =>
    (match f with
    | (Expr.FPAbs expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPMax lhs1 rhs1) =>
    (match f with
    | (Expr.FPMax lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPMin lhs1 rhs1) =>
    (match f with
    | (Expr.FPMin lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPRound rm1 expr1) =>
    (match f with
    | (Expr.FPRound rm2 expr2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (pair_expr tys1 tys2 rho expr1 expr2))
    | _ =>
      Option.none)
  | (Expr.Sqrt rm1 expr1) =>
    (match f with
    | (Expr.Sqrt rm2 expr2) =>
      (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (pair_expr tys1 tys2 rho expr1 expr2))
    | _ =>
      Option.none)
  | (Expr.FPCast exponent1 significand1 rm1 expr1) =>
    (match f with
    | (Expr.FPCast exponent2 significand2 rm2 expr2) =>
      (join_pairs (pairs_if (decide (exponent1 = exponent2))) (join_pairs (pairs_if (decide (significand1 = significand2))) (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (pair_expr tys1 tys2 rho expr1 expr2))))
    | _ =>
      Option.none)
  | (Expr.FPFromBinary exponent1 significand1 expr1) =>
    (match f with
    | (Expr.FPFromBinary exponent2 significand2 expr2) =>
      (join_pairs (pairs_if (decide (exponent1 = exponent2))) (join_pairs (pairs_if (decide (significand1 = significand2))) (pair_expr tys1 tys2 rho expr1 expr2)))
    | _ =>
      Option.none)
  | (Expr.FPToBV width1 signed1 rm1 expr1) =>
    (match f with
    | (Expr.FPToBV width2 signed2 rm2 expr2) =>
      (join_pairs (pairs_if (decide (width1 = width2))) (join_pairs (pairs_if (decide (signed1 = signed2))) (join_pairs (pair_expr tys1 tys2 rho rm1 rm2) (pair_expr tys1 tys2 rho expr1 expr2))))
    | _ =>
      Option.none)
  | (Expr.FPToReal expr1) =>
    (match f with
    | (Expr.FPToReal expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPLessThan lhs1 rhs1) =>
    (match f with
    | (Expr.FPLessThan lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPGreaterThan lhs1 rhs1) =>
    (match f with
    | (Expr.FPGreaterThan lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPLessEquals lhs1 rhs1) =>
    (match f with
    | (Expr.FPLessEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPGreaterEquals lhs1 rhs1) =>
    (match f with
    | (Expr.FPGreaterEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FPIsZero expr1) =>
    (match f with
    | (Expr.FPIsZero expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsInfinite expr1) =>
    (match f with
    | (Expr.FPIsInfinite expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsNaN expr1) =>
    (match f with
    | (Expr.FPIsNaN expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsNegative expr1) =>
    (match f with
    | (Expr.FPIsNegative expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsPositive expr1) =>
    (match f with
    | (Expr.FPIsPositive expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsNormal expr1) =>
    (match f with
    | (Expr.FPIsNormal expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.FPIsSubnormal expr1) =>
    (match f with
    | (Expr.FPIsSubnormal expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.Tuple exprs1) =>
    (match f with
    | (Expr.Tuple exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.TupleSelect tuple1 index1) =>
    (match f with
    | (Expr.TupleSelect tuple2 index2) =>
      (join_pairs (pair_expr tys1 tys2 rho tuple1 tuple2) (pairs_if (decide (index1 = index2))))
    | _ =>
      Option.none)
  | (Expr.FiniteSet elems1 base1) =>
    (match f with
    | (Expr.FiniteSet elems2 base2) =>
      (join_pairs (pair_exprs tys1 tys2 rho elems1 elems2) (pair_type tys1 tys2 rho base1 base2))
    | _ =>
      Option.none)
  | (Expr.SetAdd set1 elem1) =>
    (match f with
    | (Expr.SetAdd set2 elem2) =>
      (join_pairs (pair_expr tys1 tys2 rho set1 set2) (pair_expr tys1 tys2 rho elem1 elem2))
    | _ =>
      Option.none)
  | (Expr.ElementOfSet elem1 set1) =>
    (match f with
    | (Expr.ElementOfSet elem2 set2) =>
      (join_pairs (pair_expr tys1 tys2 rho elem1 elem2) (pair_expr tys1 tys2 rho set1 set2))
    | _ =>
      Option.none)
  | (Expr.SubsetOf lhs1 rhs1) =>
    (match f with
    | (Expr.SubsetOf lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.SetIntersection lhs1 rhs1) =>
    (match f with
    | (Expr.SetIntersection lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.SetUnion lhs1 rhs1) =>
    (match f with
    | (Expr.SetUnion lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.SetDifference lhs1 rhs1) =>
    (match f with
    | (Expr.SetDifference lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FiniteBag elems1 base1) =>
    (match f with
    | (Expr.FiniteBag elems2 base2) =>
      (join_pairs (pair_entries tys1 tys2 rho elems1 elems2) (pair_type tys1 tys2 rho base1 base2))
    | _ =>
      Option.none)
  | (Expr.BagAdd bag1 elem1) =>
    (match f with
    | (Expr.BagAdd bag2 elem2) =>
      (join_pairs (pair_expr tys1 tys2 rho bag1 bag2) (pair_expr tys1 tys2 rho elem1 elem2))
    | _ =>
      Option.none)
  | (Expr.MultiplicityInBag elem1 bag1) =>
    (match f with
    | (Expr.MultiplicityInBag elem2 bag2) =>
      (join_pairs (pair_expr tys1 tys2 rho elem1 elem2) (pair_expr tys1 tys2 rho bag1 bag2))
    | _ =>
      Option.none)
  | (Expr.BagIntersection lhs1 rhs1) =>
    (match f with
    | (Expr.BagIntersection lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BagUnion lhs1 rhs1) =>
    (match f with
    | (Expr.BagUnion lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.BagDifference lhs1 rhs1) =>
    (match f with
    | (Expr.BagDifference lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FiniteMap pairs1 default1 keys1 values1) =>
    (match f with
    | (Expr.FiniteMap pairs2 default2 keys2 values2) =>
      (join_pairs (pair_entries tys1 tys2 rho pairs1 pairs2) (join_pairs (pair_expr tys1 tys2 rho default1 default2) (join_pairs (pair_type tys1 tys2 rho keys1 keys2) (pair_type tys1 tys2 rho values1 values2))))
    | _ =>
      Option.none)
  | (Expr.MapApply map1 key1) =>
    (match f with
    | (Expr.MapApply map2 key2) =>
      (join_pairs (pair_expr tys1 tys2 rho map1 map2) (pair_expr tys1 tys2 rho key1 key2))
    | _ =>
      Option.none)
  | (Expr.MapUpdated map1 key1 value1) =>
    (match f with
    | (Expr.MapUpdated map2 key2 value2) =>
      (join_pairs (pair_expr tys1 tys2 rho map1 map2) (join_pairs (pair_expr tys1 tys2 rho key1 key2) (pair_expr tys1 tys2 rho value1 value2)))
    | _ =>
      Option.none)
  | (Expr.MapMerge mask1 map11 map21) =>
    (match f with
    | (Expr.MapMerge mask2 map12 map22) =>
      (join_pairs (pair_expr tys1 tys2 rho mask1 mask2) (join_pairs (pair_expr tys1 tys2 rho map11 map12) (pair_expr tys1 tys2 rho map21 map22)))
    | _ =>
      Option.none)
  | (Expr.PropAnd exprs1) =>
    (match f with
    | (Expr.PropAnd exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.PropOr exprs1) =>
    (match f with
    | (Expr.PropOr exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.PropImplies lhs1 rhs1) =>
    (match f with
    | (Expr.PropImplies lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.PropNot expr1) =>
    (match f with
    | (Expr.PropNot expr2) =>
      (pair_expr tys1 tys2 rho expr1 expr2)
    | _ =>
      Option.none)
  | (Expr.PropEquals lhs1 rhs1) =>
    (match f with
    | (Expr.PropEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.PropIf cond1 thenn1 elze1) =>
    (match f with
    | (Expr.PropIf cond2 thenn2 elze2) =>
      (join_pairs (pair_expr tys1 tys2 rho cond1 cond2) (join_pairs (pair_expr tys1 tys2 rho thenn1 thenn2) (pair_expr tys1 tys2 rho elze1 elze2)))
    | _ =>
      Option.none)
  | (Expr.PropAssume pred1 body1) =>
    (match f with
    | (Expr.PropAssume pred2 body2) =>
      (join_pairs (pair_expr tys1 tys2 rho pred1 pred2) (pair_expr tys1 tys2 rho body1 body2))
    | _ =>
      Option.none)
  | (Expr.ExtEquals lhs1 rhs1) =>
    (match f with
    | (Expr.ExtEquals lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.ExtElementOfSet elem1 set1) =>
    (match f with
    | (Expr.ExtElementOfSet elem2 set2) =>
      (join_pairs (pair_expr tys1 tys2 rho elem1 elem2) (pair_expr tys1 tys2 rho set1 set2))
    | _ =>
      Option.none)
  | (Expr.ExtSubsetOf lhs1 rhs1) =>
    (match f with
    | (Expr.ExtSubsetOf lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | Expr.NoTree =>
    (match f with
    | Expr.NoTree =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Expr.Choose res1 tps1 args1 tpe1 pred1) =>
    (match f with
    | (Expr.Choose res2 tps2 args2 tpe2 pred2) =>
      (join_pairs (pairs_if (decide (res1 = res2))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (join_pairs (pair_exprs tys1 tys2 rho args1 args2) (join_pairs (pair_type tys1 tys2 rho tpe1 tpe2) (pair_expr tys1 tys2 (List.cons (IdPair.IdPair res1 res2) rho) pred1 pred2)))))
    | _ =>
      Option.none)
  | (Expr.Require pred1 body1) =>
    (match f with
    | (Expr.Require pred2 body2) =>
      (join_pairs (pair_expr tys1 tys2 rho pred1 pred2) (pair_expr tys1 tys2 rho body1 body2))
    | _ =>
      Option.none)
  | (Expr.Annotated body1) =>
    (match f with
    | (Expr.Annotated body2) =>
      (pair_expr tys1 tys2 rho body1 body2)
    | _ =>
      Option.none)
  | (Expr.Ensuring body1 res1 post1) =>
    (match f with
    | (Expr.Ensuring body2 res2 post2) =>
      (join_pairs (pair_expr tys1 tys2 rho body1 body2) (pair_expr tys1 tys2 (List.cons (IdPair.IdPair res1 res2) rho) post1 post2))
    | _ =>
      Option.none)
  | (Expr.Assert pred1 body1) =>
    (match f with
    | (Expr.Assert pred2 body2) =>
      (join_pairs (pair_expr tys1 tys2 rho pred1 pred2) (pair_expr tys1 tys2 rho body1 body2))
    | _ =>
      Option.none)
  | (Expr.MatchExpr scrutinee1 cases1) =>
    (match f with
    | (Expr.MatchExpr scrutinee2 cases2) =>
      (join_pairs (pair_expr tys1 tys2 rho scrutinee1 scrutinee2) (pair_cases tys1 tys2 rho cases1 cases2))
    | _ =>
      Option.none)
  | (Expr.Passes in1 out1 cases1) =>
    (match f with
    | (Expr.Passes in2 out2 cases2) =>
      (join_pairs (pair_expr tys1 tys2 rho in1 in2) (join_pairs (pair_expr tys1 tys2 rho out1 out2) (pair_cases tys1 tys2 rho cases1 cases2)))
    | _ =>
      Option.none)
  | (Expr.JVMDivision lhs1 rhs1) =>
    (match f with
    | (Expr.JVMDivision lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.JVMRemainder lhs1 rhs1) =>
    (match f with
    | (Expr.JVMRemainder lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.JVMShiftLeft lhs1 rhs1) =>
    (match f with
    | (Expr.JVMShiftLeft lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.JVMAShiftRight lhs1 rhs1) =>
    (match f with
    | (Expr.JVMAShiftRight lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.JVMLShiftRight lhs1 rhs1) =>
    (match f with
    | (Expr.JVMLShiftRight lhs2 rhs2) =>
      (join_pairs (pair_expr tys1 tys2 rho lhs1 lhs2) (pair_expr tys1 tys2 rho rhs1 rhs2))
    | _ =>
      Option.none)
  | (Expr.FiniteArray elems1) =>
    (match f with
    | (Expr.FiniteArray elems2) =>
      (pair_exprs tys1 tys2 rho elems1 elems2)
    | _ =>
      Option.none)
  | (Expr.LargeArray elems1 default1 size1) =>
    (match f with
    | (Expr.LargeArray elems2 default2 size2) =>
      (join_pairs (pair_array_entries tys1 tys2 rho elems1 elems2) (join_pairs (pair_expr tys1 tys2 rho default1 default2) (pair_expr tys1 tys2 rho size1 size2)))
    | _ =>
      Option.none)
  | (Expr.ArraySelect array1 index1) =>
    (match f with
    | (Expr.ArraySelect array2 index2) =>
      (join_pairs (pair_expr tys1 tys2 rho array1 array2) (pair_expr tys1 tys2 rho index1 index2))
    | _ =>
      Option.none)
  | (Expr.ArrayUpdated array1 index1 value1) =>
    (match f with
    | (Expr.ArrayUpdated array2 index2 value2) =>
      (join_pairs (pair_expr tys1 tys2 rho array1 array2) (join_pairs (pair_expr tys1 tys2 rho index1 index2) (pair_expr tys1 tys2 rho value1 value2)))
    | _ =>
      Option.none)
  | (Expr.ArrayLength array1) =>
    (match f with
    | (Expr.ArrayLength array2) =>
      (pair_expr tys1 tys2 rho array1 array2)
    | _ =>
      Option.none)
  | (Expr.Decreases body1) =>
    (match f with
    | (Expr.Decreases body2) =>
      (pair_expr tys1 tys2 rho body1 body2)
    | _ =>
      Option.none)
  | (Expr.Max exprs1) =>
    (match f with
    | (Expr.Max exprs2) =>
      (pair_exprs tys1 tys2 rho exprs1 exprs2)
    | _ =>
      Option.none)
  | (Expr.SizedADT id1 tps1 args1 size1) =>
    (match f with
    | (Expr.SizedADT id2 tps2 args2 size2) =>
      (join_pairs (pairs_if (decide (id1 = id2))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (join_pairs (pair_exprs tys1 tys2 rho args1 args2) (pair_expr tys1 tys2 rho size1 size2))))
    | _ =>
      Option.none)
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf e, 4)
decreasing_by all_goals pair_decreasing

def pair_type (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (t : Ty) (u : Ty) : Option (List IdPair) :=
  (if _h : (bound tys1 t) = true then
    (if _h : (bound tys2 u) = true then
      (pair_bound_left tys1 tys2 t u)
    else
      (pair_unfold_left tys1 tys2 t u))
  else
    (if _h : (bound tys2 u) = true then
      (pair_unfold_right tys1 tys2 t u)
    else
      (pair_shape tys1 tys2 rho t u)))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf t, 2)
decreasing_by all_goals pair_decreasing

def pair_unfold_left (bs : List TypeBinding) (tys2 : List TypeBinding) (t : Ty) (u : Ty) : Option (List IdPair) :=
  (match bs with
  | List.nil =>
    Option.none
  | (List.cons (TypeBinding.TypeBinding x t1 tenv) rest) =>
    (if _h : (Ty.TypeParameter x) = t then
      (closed_pairs (pair_type tenv tys2 List.nil t1 u))
    else
      (pair_unfold_left rest tys2 t u)))
termination_by (sizeOf bs + sizeOf tys2, sizeOf t, 0)
decreasing_by all_goals pair_decreasing

def pair_unfold_right (tys1 : List TypeBinding) (bs : List TypeBinding) (t : Ty) (u : Ty) : Option (List IdPair) :=
  (match bs with
  | List.nil =>
    Option.none
  | (List.cons (TypeBinding.TypeBinding y u1 uenv) rest) =>
    (if _h : (Ty.TypeParameter y) = u then
      (closed_pairs (pair_type tys1 uenv List.nil t u1))
    else
      (pair_unfold_right tys1 rest t u)))
termination_by (sizeOf tys1 + sizeOf bs, sizeOf t, 0)
decreasing_by all_goals pair_decreasing

def pair_bound_left (bs : List TypeBinding) (tys2 : List TypeBinding) (t : Ty) (u : Ty) : Option (List IdPair) :=
  (match bs with
  | List.nil =>
    Option.none
  | (List.cons (TypeBinding.TypeBinding x t1 tenv) rest) =>
    (if _h : (Ty.TypeParameter x) = t then
      (pair_bound_right tenv t1 tys2 u)
    else
      (pair_bound_left rest tys2 t u)))
termination_by (sizeOf bs + sizeOf tys2, sizeOf t, 0)
decreasing_by all_goals pair_decreasing

def pair_bound_right (tenv : List TypeBinding) (t : Ty) (bs : List TypeBinding) (u : Ty) : Option (List IdPair) :=
  (match bs with
  | List.nil =>
    Option.none
  | (List.cons (TypeBinding.TypeBinding y u1 uenv) rest) =>
    (if _h : (Ty.TypeParameter y) = u then
      (forget_pairs (pair_type tenv uenv List.nil t u1))
    else
      (pair_bound_right tenv t rest u)))
termination_by (sizeOf tenv + sizeOf bs, 0, 0)
decreasing_by all_goals pair_decreasing

def pair_shape (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (t : Ty) (u : Ty) : Option (List IdPair) :=
  match t with
  | Ty.IntegerType =>
    (match u with
    | Ty.IntegerType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Ty.BooleanType =>
    (match u with
    | Ty.BooleanType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Ty.UnitType =>
    (match u with
    | Ty.UnitType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Ty.CharType =>
    (match u with
    | Ty.CharType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Ty.RealType =>
    (match u with
    | Ty.RealType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | Ty.StringType =>
    (match u with
    | Ty.StringType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Ty.BVType signed1 width1) =>
    (match u with
    | (Ty.BVType signed2 width2) =>
      (join_pairs (pairs_if (decide (signed1 = signed2))) (pairs_if (decide (width1 = width2))))
    | _ =>
      Option.none)
  | (Ty.FPType exponent1 significand1) =>
    (match u with
    | (Ty.FPType exponent2 significand2) =>
      (join_pairs (pairs_if (decide (exponent1 = exponent2))) (pairs_if (decide (significand1 = significand2))))
    | _ =>
      Option.none)
  | Ty.RoundingModeType =>
    (match u with
    | Ty.RoundingModeType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Ty.TypeParameter id1) =>
    (match u with
    | (Ty.TypeParameter id2) =>
      (pairs_if (decide (id1 = id2)))
    | _ =>
      Option.none)
  | (Ty.TupleType elems1) =>
    (match u with
    | (Ty.TupleType elems2) =>
      (pair_types tys1 tys2 rho elems1 elems2)
    | _ =>
      Option.none)
  | (Ty.SetType elem1) =>
    (match u with
    | (Ty.SetType elem2) =>
      (pair_type tys1 tys2 rho elem1 elem2)
    | _ =>
      Option.none)
  | (Ty.BagType elem1) =>
    (match u with
    | (Ty.BagType elem2) =>
      (pair_type tys1 tys2 rho elem1 elem2)
    | _ =>
      Option.none)
  | (Ty.MapType from1 to1) =>
    (match u with
    | (Ty.MapType from2 to2) =>
      (join_pairs (pair_type tys1 tys2 rho from1 from2) (pair_type tys1 tys2 rho to1 to2))
    | _ =>
      Option.none)
  | (Ty.FunctionType from1 to1) =>
    (match u with
    | (Ty.FunctionType from2 to2) =>
      (join_pairs (pair_types tys1 tys2 rho from1 from2) (pair_type tys1 tys2 rho to1 to2))
    | _ =>
      Option.none)
  | (Ty.ADTType sort1 args1) =>
    (match u with
    | (Ty.ADTType sort2 args2) =>
      (join_pairs (pairs_if (decide (sort1 = sort2))) (pair_types tys1 tys2 rho args1 args2))
    | _ =>
      Option.none)
  | (Ty.RefinementType id1 base1 prop1) =>
    (match u with
    | (Ty.RefinementType id2 base2 prop2) =>
      (join_pairs (pair_type tys1 tys2 rho base1 base2) (pair_expr tys1 tys2 (List.cons (IdPair.IdPair id1 id2) rho) prop1 prop2))
    | _ =>
      Option.none)
  | Ty.PropType =>
    (match u with
    | Ty.PropType =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Ty.PiType params1 to1) =>
    (match u with
    | (Ty.PiType params2 to2) =>
      (join_pairs (pair_params tys1 tys2 rho params1 params2) (pair_type tys1 tys2 (bind_pairs params1 params2 rho) to1 to2))
    | _ =>
      Option.none)
  | (Ty.SigmaType params1 to1) =>
    (match u with
    | (Ty.SigmaType params2 to2) =>
      (join_pairs (pair_params tys1 tys2 rho params1 params2) (pair_type tys1 tys2 (bind_pairs_seq params1 params2 rho) to1 to2))
    | _ =>
      Option.none)
  | (Ty.ArrayType base1) =>
    (match u with
    | (Ty.ArrayType base2) =>
      (pair_type tys1 tys2 rho base1 base2)
    | _ =>
      Option.none)
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf t, 1)
decreasing_by all_goals pair_decreasing

def pair_params (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (ps : List Param) (qs : List Param) : Option (List IdPair) :=
  (match ps with
  | List.nil =>
    (match qs with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons (Param.Param x t) ps2) =>
    (match qs with
    | (List.cons (Param.Param y u) qs2) =>
      (join_pairs (pair_type tys1 tys2 rho t u) (pair_params tys1 tys2 (List.cons (IdPair.IdPair x y) rho) ps2 qs2))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf ps, 4)
decreasing_by all_goals pair_decreasing

def pair_exprs (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (es : List Expr) (fs : List Expr) : Option (List IdPair) :=
  (match es with
  | List.nil =>
    (match fs with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons e es2) =>
    (match fs with
    | (List.cons f fs2) =>
      (join_pairs (pair_expr tys1 tys2 rho e f) (pair_exprs tys1 tys2 rho es2 fs2))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf es, 4)
decreasing_by all_goals pair_decreasing

def pair_entries (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (es : List ExprPair) (fs : List ExprPair) : Option (List IdPair) :=
  (match es with
  | List.nil =>
    (match fs with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons (ExprPair.ExprPair a b) es2) =>
    (match fs with
    | (List.cons (ExprPair.ExprPair c d) fs2) =>
      (join_pairs (join_pairs (pair_expr tys1 tys2 rho a c) (pair_expr tys1 tys2 rho b d)) (pair_entries tys1 tys2 rho es2 fs2))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf es, 4)
decreasing_by all_goals pair_decreasing

def pair_types (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (ts : List Ty) (us : List Ty) : Option (List IdPair) :=
  (match ts with
  | List.nil =>
    (match us with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons t ts2) =>
    (match us with
    | (List.cons u us2) =>
      (join_pairs (pair_type tys1 tys2 rho t u) (pair_types tys1 tys2 rho ts2 us2))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf ts, 4)
decreasing_by all_goals pair_decreasing

def pair_array_entries (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (es : List ArrayEntry) (fs : List ArrayEntry) : Option (List IdPair) :=
  (match es with
  | List.nil =>
    (match fs with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons (ArrayEntry.ArrayEntry i e) es2) =>
    (match fs with
    | (List.cons (ArrayEntry.ArrayEntry j g) fs2) =>
      (join_pairs (pairs_if (decide (i = j))) (join_pairs (pair_expr tys1 tys2 rho e g) (pair_array_entries tys1 tys2 rho es2 fs2)))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf es, 4)
decreasing_by all_goals pair_decreasing

def pair_pattern (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (p : Pattern) (q : Pattern) : Option (List IdPair) :=
  (match p with
  | (Pattern.WildcardPattern b) =>
    (match q with
    | (Pattern.WildcardPattern c) =>
      (pairs_if (same_binder b c))
    | _ =>
      Option.none)
  | (Pattern.ADTPattern b id1 subs1) =>
    (match q with
    | (Pattern.ADTPattern c id2 subs2) =>
      (join_pairs (pairs_if ((same_binder b c) && (decide (id1 = id2)))) (pair_patterns tys1 tys2 rho subs1 subs2))
    | _ =>
      Option.none)
  | (Pattern.TuplePattern b subs1) =>
    (match q with
    | (Pattern.TuplePattern c subs2) =>
      (join_pairs (pairs_if (same_binder b c)) (pair_patterns tys1 tys2 rho subs1 subs2))
    | _ =>
      Option.none)
  | (Pattern.LiteralPattern b lit1) =>
    (match q with
    | (Pattern.LiteralPattern c lit2) =>
      (join_pairs (pairs_if (same_binder b c)) (pair_expr tys1 tys2 rho lit1 lit2))
    | _ =>
      Option.none)
  | (Pattern.AlternativePattern b subs1) =>
    (match q with
    | (Pattern.AlternativePattern c subs2) =>
      (join_pairs (pairs_if (same_binder b c)) (pair_patterns tys1 tys2 rho subs1 subs2))
    | _ =>
      Option.none)
  | (Pattern.RefinementPattern under1 x1 pred1) =>
    (match q with
    | (Pattern.RefinementPattern under2 x2 pred2) =>
      (join_pairs (pair_pattern tys1 tys2 rho under1 under2) (pair_expr tys1 tys2 (List.cons (IdPair.IdPair x1 x2) rho) pred1 pred2))
    | _ =>
      Option.none)
  | (Pattern.UnapplyPattern b recs1 id1 tps1 ie1 iet1 get1 gett1 subs1) =>
    (match q with
    | (Pattern.UnapplyPattern c recs2 id2 tps2 ie2 iet2 get2 gett2 subs2) =>
      (join_pairs (pairs_if ((same_binder b c) && ((decide (id1 = id2)) && ((decide (ie1 = ie2)) && (decide (get1 = get2)))))) (join_pairs (pair_types tys1 tys2 rho tps1 tps2) (join_pairs (pair_types tys1 tys2 rho iet1 iet2) (join_pairs (pair_types tys1 tys2 rho gett1 gett2) (join_pairs (pair_exprs tys1 tys2 rho recs1 recs2) (pair_patterns tys1 tys2 rho subs1 subs2))))))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf p, 4)
decreasing_by all_goals pair_decreasing

def pair_patterns (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (ps : List Pattern) (qs : List Pattern) : Option (List IdPair) :=
  (match ps with
  | List.nil =>
    (match qs with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons p ps2) =>
    (match qs with
    | (List.cons q qs2) =>
      (join_pairs (pair_pattern tys1 tys2 rho p q) (pair_patterns tys1 tys2 rho ps2 qs2))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf ps, 4)
decreasing_by all_goals pair_decreasing

def pair_guard (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (g : Option Expr) (h : Option Expr) : Option (List IdPair) :=
  (match g with
  | Option.none =>
    (match h with
    | Option.none =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (Option.some e) =>
    (match h with
    | (Option.some f) =>
      (pair_expr tys1 tys2 rho e f)
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf g, 4)
decreasing_by all_goals pair_decreasing

def pair_cases (tys1 : List TypeBinding) (tys2 : List TypeBinding) (rho : List IdPair) (cs : List MatchCase) (ds : List MatchCase) : Option (List IdPair) :=
  (match cs with
  | List.nil =>
    (match ds with
    | List.nil =>
      (Option.some List.nil)
    | _ =>
      Option.none)
  | (List.cons (MatchCase.MatchCase p g r) cs2) =>
    (match ds with
    | (List.cons (MatchCase.MatchCase q h s) ds2) =>
      (let inner := (binder_pairs p q rho)
      (join_pairs (pair_pattern tys1 tys2 rho p q) (join_pairs (pair_guard tys1 tys2 inner g h) (join_pairs (pair_expr tys1 tys2 inner r s) (pair_cases tys1 tys2 rho cs2 ds2)))))
    | _ =>
      Option.none))
termination_by (sizeOf tys1 + sizeOf tys2, sizeOf cs, 4)
decreasing_by all_goals pair_decreasing
end

def unbound (y : Id) (vars : List Binding) : Bool :=
  (match vars with
  | List.nil =>
    true
  | (List.cons (Binding.Binding z _) rest) =>
    ((!(decide (y = z))) && (unbound y rest)))

mutual
def equiv_value (v : Value) (w : Value) : Bool :=
  match v with
  | (Value.IntV _) =>
    (decide (v = w))
  | (Value.BoolV _) =>
    (decide (v = w))
  | Value.UnitV =>
    (decide (v = w))
  | (Value.CharV _) =>
    (decide (v = w))
  | (Value.RealV _ _) =>
    (decide (v = w))
  | (Value.StringV _) =>
    (decide (v = w))
  | (Value.BVV _ _ _) =>
    (decide (v = w))
  | (Value.FPV _ _ _) =>
    (decide (v = w))
  | (Value.RoundingModeV _) =>
    (decide (v = w))
  | (Value.TupleV vs) =>
    (match w with
    | (Value.TupleV ws) =>
      (equiv_values vs ws)
    | _ =>
      false)
  | (Value.ClosureV ps b env) =>
    (match env with
    | (Env.Env tys vars) =>
      (match w with
      | (Value.ClosureV qs c (Env.Env tys2 vars2)) =>
        (match (join_pairs (pair_params tys tys2 List.nil ps qs) (pair_expr tys tys2 (bind_pairs ps qs List.nil) b c)) with
        | (Option.some pairs) =>
          (equiv_captures pairs vars vars2)
        | Option.none =>
          false)
      | _ =>
        false))
  | (Value.SetV t xs) =>
    (match w with
    | (Value.SetV u ys) =>
      ((decide ((erase t) = (erase u))) && (equiv_values xs ys))
    | _ =>
      false)
  | (Value.BagV t xs) =>
    (match w with
    | (Value.BagV u ys) =>
      ((decide ((erase t) = (erase u))) && (equiv_bag xs ys))
    | _ =>
      false)
  | (Value.MapV k t xs d) =>
    (match w with
    | (Value.MapV k2 t2 ys e) =>
      (((decide ((erase k) = (erase k2))) && (decide ((erase t) = (erase t2)))) && ((equiv_map xs ys) && (equiv_value d e)))
    | _ =>
      false)
  | (Value.ADTV c tps vs) =>
    (match w with
    | (Value.ADTV c2 tps2 ws) =>
      (((decide (c = c2)) && (decide (tps = tps2))) && (equiv_values vs ws))
    | _ =>
      false)
  | (Value.PropV t env) =>
    (match env with
    | (Env.Env tys vars) =>
      (match w with
      | (Value.PropV u (Env.Env tys2 vars2)) =>
        (match (pair_expr tys tys2 List.nil t u) with
        | (Option.some pairs) =>
          (equiv_captures pairs vars vars2)
        | Option.none =>
          false)
      | _ =>
        false))
  | (Value.ArrayV xs) =>
    (match w with
    | (Value.ArrayV ys) =>
      (equiv_values xs ys)
    | _ =>
      false)
termination_by (sizeOf v + sizeOf w, 0, 0)

def equiv_values (vs : List Value) (ws : List Value) : Bool :=
  (match vs with
  | List.nil =>
    (match ws with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons v vs2) =>
    (match ws with
    | (List.cons w ws2) =>
      ((equiv_value v w) && (equiv_values vs2 ws2))
    | _ =>
      false))
termination_by (sizeOf vs + sizeOf ws, 0, 0)

def equiv_bag (xs : List BagEntry) (ys : List BagEntry) : Bool :=
  (match xs with
  | List.nil =>
    (match ys with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons (BagEntry.BagEntry v n) xs2) =>
    (match ys with
    | (List.cons (BagEntry.BagEntry w m) ys2) =>
      (((decide (n = m)) && (equiv_value v w)) && (equiv_bag xs2 ys2))
    | _ =>
      false))
termination_by (sizeOf xs + sizeOf ys, 0, 0)

def equiv_map (xs : List MapEntry) (ys : List MapEntry) : Bool :=
  (match xs with
  | List.nil =>
    (match ys with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons (MapEntry.MapEntry k v) xs2) =>
    (match ys with
    | (List.cons (MapEntry.MapEntry l w) ys2) =>
      (((equiv_value k l) && (equiv_value v w)) && (equiv_map xs2 ys2))
    | _ =>
      false))
termination_by (sizeOf xs + sizeOf ys, 0, 0)

def equiv_captures (pairs : List IdPair) (vars1 : List Binding) (vars2 : List Binding) : Bool :=
  (match pairs with
  | List.nil =>
    true
  | (List.cons (IdPair.IdPair x y) rest) =>
    ((equiv_lookup x vars1 y vars2) && (equiv_captures rest vars1 vars2)))
termination_by (sizeOf vars1 + sizeOf vars2, 2, sizeOf pairs)

def equiv_lookup (x : Id) (vars1 : List Binding) (y : Id) (vars2 : List Binding) : Bool :=
  (match vars1 with
  | List.nil =>
    (unbound y vars2)
  | (List.cons (Binding.Binding z v) rest) =>
    (if _h : x = z then
      (equiv_found v y vars2)
    else
      (equiv_lookup x rest y vars2)))
termination_by (sizeOf vars1 + sizeOf vars2, 1, 0)

def equiv_found (v : Value) (y : Id) (vars2 : List Binding) : Bool :=
  (match vars2 with
  | List.nil =>
    false
  | (List.cons (Binding.Binding z w) rest) =>
    (if _h : y = z then
      (equiv_value v w)
    else
      (equiv_found v y rest)))
termination_by (sizeOf v + sizeOf vars2, 0, 0)
end

def equiv_chain (v : Value) (vs : List Value) (w : Value) : Bool :=
  (match vs with
  | List.nil =>
    ((equiv_value v w) || (equiv_value w v))
  | (List.cons u rest) =>
    (((equiv_value v u) || (equiv_value u v)) && (equiv_chain u rest w)))

def value_holds (O : Oracle) (P : Program) (v : Value) : Bool :=
  (match v with
  | (Value.BoolV b) =>
    b
  | (Value.PropV t env) =>
    (O.prop_holds P env t)
  | _ =>
    false)

def value_fails (O : Oracle) (P : Program) (v : Value) : Bool :=
  (match v with
  | (Value.BoolV b) =>
    (!b)
  | (Value.PropV t env) =>
    (O.prop_fails P env t)
  | _ =>
    false)

def all_hold (O : Oracle) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons e rest) =>
    ((O.holds P env e) && (all_hold O P env rest)))

def some_holds (O : Oracle) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons e rest) =>
    ((O.holds P env e) || ((O.fails P env e) && (some_holds O P env rest))))

def some_fails (O : Oracle) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons e rest) =>
    ((O.fails P env e) || ((O.holds P env e) && (some_fails O P env rest))))

def all_fail (O : Oracle) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons e rest) =>
    ((O.fails P env e) && (all_fail O P env rest)))

def all_ext_equal (O : Oracle) (P : Program) (xs : List Value) (ys : List Value) : Bool :=
  (match xs with
  | List.nil =>
    (match ys with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons x rest) =>
    (match ys with
    | List.nil =>
      false
    | (List.cons y more) =>
      ((O.ext_equal P x y) && (all_ext_equal O P rest more))))

def ext_member (O : Oracle) (P : Program) (xs : List Value) (v : Value) : Bool :=
  (match xs with
  | List.nil =>
    false
  | (List.cons x rest) =>
    ((O.ext_equal P v x) || (ext_member O P rest v)))

def ext_subset (O : Oracle) (P : Program) (xs : List Value) (ys : List Value) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons x rest) =>
    ((ext_member O P ys x) && (ext_subset O P rest ys)))

def equiv_result (r : Result Value) (s : Result Value) : Bool :=
  (match r with
  | (Result.Ok v) =>
    (match s with
    | (Result.Ok w) =>
      (equiv_value v w)
    | _ =>
      false)
  | Result.Stuck =>
    (match s with
    | Result.Stuck =>
      true
    | _ =>
      false)
  | Result.OutOfFuel =>
    (match s with
    | Result.OutOfFuel =>
      true
    | _ =>
      false))

def respects_value_eq (O : Oracle) (P : Program) (fuel : Int) (a : Value) (b : Value) (a2 : Value) (b2 : Value) : Bool :=
  ((!((equiv_value a a2) && (equiv_value b b2))) || (decide ((O.value_eq P fuel a b) = (O.value_eq P fuel a2 b2))))

def respects_set_contains (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (v : Value) (ys : List Value) (w : Value) : Bool :=
  ((!((equiv_values xs ys) && (equiv_value v w))) || (decide ((O.set_contains P fuel xs v) = (O.set_contains P fuel ys w))))

def respects_subset (O : Oracle) (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) (xs2 : List Value) (ys2 : List Value) : Bool :=
  ((!((equiv_values xs xs2) && (equiv_values ys ys2))) || (decide ((O.subset P fuel xs ys) = (O.subset P fuel xs2 ys2))))

def respects_bag_get (O : Oracle) (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (ys : List BagEntry) (w : Value) : Bool :=
  ((!((equiv_bag xs ys) && (equiv_value v w))) || (decide ((O.bag_get P fuel xs v) = (O.bag_get P fuel ys w))))

def respects_map_get (O : Oracle) (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (d : Value) (ys : List MapEntry) (l : Value) (e : Value) : Bool :=
  ((!((equiv_map xs ys) && ((equiv_value k l) && (equiv_value d e)))) || (equiv_result (O.map_get P fuel xs k d) (O.map_get P fuel ys l e)))

def respects_resolve (O : Oracle) (tys1 : List TypeBinding) (t : Ty) (tys2 : List TypeBinding) (u : Ty) : Bool :=
  (match (pair_type tys1 tys2 List.nil t u) with
  | Option.none =>
    true
  | (Option.some _) =>
    (decide ((erase (O.resolve tys1 t)) = (erase (O.resolve tys2 u)))))

def respects_resolve_all (O : Oracle) (tys1 : List TypeBinding) (ts : List Ty) (tys2 : List TypeBinding) (us : List Ty) : Bool :=
  (match (pair_types tys1 tys2 List.nil ts us) with
  | Option.none =>
    true
  | (Option.some _) =>
    (decide ((erase_all (O.resolve_all tys1 ts)) = (erase_all (O.resolve_all tys2 us)))))

def respects_assumption (O : Oracle) (P : Program) (env : Env) (p : Expr) (env2 : Env) (q : Expr) : Bool :=
  ((!(equiv_value (Value.PropV p env) (Value.PropV q env2))) || ((decide ((O.assumption_holds P env p) = (O.assumption_holds P env2 q))) && (decide ((O.assumption_fails P env p) = (O.assumption_fails P env2 q)))))

def respects_admits (O : Oracle) (P : Program) (t : Ty) (v : Value) (w : Value) : Bool :=
  ((!(equiv_value v w)) || (decide ((O.admits P t v) = (O.admits P t w))))

def inert_expr (e : Expr) : Bool :=
  (match e with
  | (Expr.IntegerLiteral _) =>
    true
  | (Expr.BooleanLiteral _) =>
    true
  | Expr.UnitLiteral =>
    true
  | Expr.Error =>
    true
  | _ =>
    false)

def admitted (O : Oracle) (P : Program) (t : Ty) (v : Value) : Bool :=
  ((admissible O P t v) && (match v with
  | (Value.ClosureV _ body _) =>
    ((inert_expr body) || (O.admits P (erase t) v))
  | _ =>
    false))

def respects_has_type (O : Oracle) (P : Program) (env : Env) (x : Id) (v : Value) (tpe : Ty) (env2 : Env) (y : Id) (w : Value) (tpe2 : Ty) : Bool :=
  ((!((equiv_value v w) && (equiv_value (Value.ClosureV (List.cons (Param.Param x tpe) List.nil) Expr.UnitLiteral env) (Value.ClosureV (List.cons (Param.Param y tpe2) List.nil) Expr.UnitLiteral env2)))) || (decide ((O.has_type P env v tpe) = (O.has_type P env2 w tpe2))))

mutual
def call_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (f : Id) (tps : List Ty) (tenv : List TypeBinding) (vs : List Value) : Result Value :=
  (if _h : fuel ≤ (0 : Int) then
    Result.OutOfFuel
  else
    (match P with
    | (Program.Program fs _ _ _ _ _) =>
      (match (lookup_fun fs f) with
      | Result.Ok fd =>
        (match fd with
        | (FunDef.FunDef _ tparams params _ _ body) =>
          (match (bind_all params vs) with
          | Result.Ok bs =>
            (eval_with O qa P guarded (fuel - (1 : Int)) (Env.Env (bind_types tparams tps tenv) bs) body)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))
termination_by (fuel.toNat, 0, 0)

def eval_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  match e with
  | (Expr.Assume pred body) =>
    (match (eval_bool_with O qa P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_with O qa P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Variable x) =>
    (lookup_var (env_vars env) x)
  | (Expr.Let x value body) =>
    (match (eval_with O qa P guarded fuel env value) with
    | Result.Ok v =>
      (eval_with O qa P guarded fuel (env_bind env x v) body)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Application callee args) =>
    (match (eval_with O qa P guarded fuel env callee) with
    | Result.Ok f =>
      (match (eval_list_with O qa P guarded fuel env args) with
      | Result.Ok vs =>
        (apply_with O qa P guarded fuel f vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Lambda params body) =>
    (Result.Ok (Value.ClosureV params body (capture env e)))
  | (Expr.Forall params body) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.UninterpretedCall f tps args) =>
    (match (eval_list_with O qa P guarded fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is f (erase_all (O.resolve_all (env_types env) tps))) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (eval_with O qa P guarded (fuel - (1 : Int)) (Env.Env List.nil bs) body)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | Expr.Error =>
    Result.Stuck
  | (Expr.FunctionInvocation f tps args) =>
    (match (eval_list_with O qa P guarded fuel env args) with
    | Result.Ok vs =>
      (call_with O qa P guarded fuel f tps (env_types env) vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IfExpr cond thenn elze) =>
    (match (eval_bool_with O qa P guarded fuel env cond) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_with O qa P guarded fuel env thenn)
      else
        (eval_with O qa P guarded fuel env elze))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.CharLiteral c) =>
    (Result.Ok (Value.CharV c))
  | (Expr.BVLiteral s w x) =>
    (Result.Ok (Value.BVV s w x))
  | (Expr.IntegerLiteral i) =>
    (Result.Ok (Value.IntV i))
  | (Expr.FractionLiteral n d) =>
    (real n d)
  | (Expr.FPLiteral e s x) =>
    (Result.Ok (Value.FPV e s (fp_canonical e s x)))
  | (Expr.BooleanLiteral b) =>
    (Result.Ok (Value.BoolV b))
  | (Expr.StringLiteral cs) =>
    (Result.Ok (Value.StringV cs))
  | Expr.UnitLiteral =>
    (Result.Ok Value.UnitV)
  | Expr.RoundNearestTiesToEven =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNE))
  | Expr.RoundNearestTiesToAway =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RNA))
  | Expr.RoundTowardPositive =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTP))
  | Expr.RoundTowardNegative =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTN))
  | Expr.RoundTowardZero =>
    (Result.Ok (Value.RoundingModeV RoundingMode.RTZ))
  | (Expr.ADT c tps args) =>
    (match (eval_list_with O qa P guarded fuel env args) with
    | Result.Ok vs =>
      (construct_with O qa P guarded fuel env c tps vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IsConstructor adt c) =>
    (match (eval_with O qa P guarded fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV d _ _) =>
        (Result.Ok (Value.BoolV (decide (c = d))))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ADTSelector adt sel) =>
    (match (eval_with O qa P guarded fuel env adt) with
    | Result.Ok v =>
      (match v with
      | (Value.ADTV c _ vs) =>
        (match P with
        | (Program.Program _ cs _ _ _ _) =>
          (match (lookup_ctor cs c) with
          | Result.Ok k =>
            (match k with
            | (Constructor.Constructor _ _ fields) =>
              (select_field fields vs sel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Equals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (O.value_eq P fuel a b) with
        | Result.Ok same =>
          (Result.Ok (Value.BoolV same))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.And es) =>
    (eval_and_with O qa P guarded fuel env es)
  | (Expr.Or es) =>
    (eval_or_with O qa P guarded fuel env es)
  | (Expr.Implies lhs rhs) =>
    (match (eval_bool_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (if _h : a = true then
        (match (eval_bool_with O qa P guarded fuel env rhs) with
        | Result.Ok b =>
          (Result.Ok (Value.BoolV b))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok (Value.BoolV true)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Not expr) =>
    (match (eval_bool_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (Result.Ok (Value.BoolV (!a)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringConcat lhs rhs) =>
    (match (eval_string_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_string_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (Result.Ok (Value.StringV (append_chars a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubString expr start end_) =>
    (match (eval_string_with O qa P guarded fuel env expr) with
    | Result.Ok cs =>
      (match (eval_int_with O qa P guarded fuel env start) with
      | Result.Ok b =>
        (match (eval_int_with O qa P guarded fuel env end_) with
        | Result.Ok c =>
          (if _h : (b < (0 : Int)) ∨ (c ≤ b) then
            (Result.Ok (Value.StringV List.nil))
          else
            (Result.Ok (Value.StringV (take (c - b) (drop b cs)))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.StringLength expr) =>
    (match (eval_string_with O qa P guarded fuel env expr) with
    | Result.Ok cs =>
      (Result.Ok (Value.IntV (length cs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Plus lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_plus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Minus lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_minus a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.UMinus expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (arith_neg a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Times lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_times a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Division lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_div a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Remainder lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_rem a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Modulo lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (arith_mod a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessThan lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterThan lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_lt b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LessEquals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le a b) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.GreaterEquals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (match (arith_le b a) with
        | Result.Ok r =>
          (Result.Ok (Value.BoolV r))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNot expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.BVV s w (((pow2 w) - (1 : Int)) - x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAnd lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AndOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVOr lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.OrOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVXor lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.XorOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVShiftLeft lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVAShiftRight lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVLShiftRight lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (bv_binary BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVNarrowingCast expr w) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVWideningCast expr w) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (bv_cast a w)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVUnsignedToSigned expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV false w x) =>
        (Result.Ok (Value.BVV true w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVSignedToUnsigned expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV true w x) =>
        (Result.Ok (Value.BVV false w x))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BVToInt expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV s w x) =>
        (Result.Ok (Value.IntV (bv_int s w x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.IntToBV w s expr) =>
    (match (eval_int_with O qa P guarded fuel env expr) with
    | Result.Ok i =>
      (Result.Ok (bv s w i))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPEquals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPEqRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAdd rm lhs rhs) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval_with O qa P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPAddOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPSub rm lhs rhs) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval_with O qa P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPSubOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPUMinus expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_neg e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFMA rm e1 e2 e3) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env e1) with
      | Result.Ok a =>
        (match (eval_with O qa P guarded fuel env e2) with
        | Result.Ok b =>
          (match (eval_with O qa P guarded fuel env e3) with
          | Result.Ok c =>
            (match a with
            | (Value.FPV e s x) =>
              (match b with
              | (Value.FPV e2 s2 y) =>
                (match c with
                | (Value.FPV e3 s3 z) =>
                  (if _h : ((e = e2) ∧ (s = s2)) ∧ ((e = e3) ∧ (s = s3)) then
                    (Result.Ok (Value.FPV e s (fp_fma m e s x y z)))
                  else
                    Result.Stuck)
                | _ =>
                  Result.Stuck)
              | _ =>
                Result.Stuck)
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMul rm lhs rhs) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval_with O qa P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPMulOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPDiv rm lhs rhs) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env lhs) with
      | Result.Ok a =>
        (match (eval_with O qa P guarded fuel env rhs) with
        | Result.Ok b =>
          (fp_binary FPOp.FPDivOp m a b)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPAbs expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (Result.Ok (Value.FPV e s (fp_abs e s x)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMax lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMaxOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPMin lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_binary FPOp.FPMinOp RoundingMode.RNE a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPRound rm expr) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_round_integral m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Sqrt rm expr) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (Result.Ok (Value.FPV e s (fp_sqrt m e s x)))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPCast e s rm expr) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env expr) with
      | Result.Ok a =>
        (match (fp_cast m e s a) with
        | Result.Ok x =>
          (Result.Ok (Value.FPV e s x))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPFromBinary e s expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.BVV _ w x) =>
        (if _h : w = (e + s) then
          (Result.Ok (Value.FPV e s (fp_canonical e s x)))
        else
          Result.Stuck)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToBV w sg rm expr) =>
    (match (eval_rm_with O qa P guarded fuel env rm) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env expr) with
      | Result.Ok a =>
        (match a with
        | (Value.FPV e s x) =>
          (let lo := (if _h : sg = true then
              ((0 : Int) - (pow2 (w - (1 : Int))))
            else
              (0 : Int))
          (let hi := (if _h : sg = true then
              ((pow2 (w - (1 : Int))) - (1 : Int))
            else
              ((pow2 w) - (1 : Int)))
          (Result.Ok (bv sg w (fp_to_int m e s x lo hi)))))
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPToReal expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (match a with
      | (Value.FPV e s x) =>
        (if _h : ((fp_nan e s x) = true) ∨ ((fp_inf e s x) = true) then
          Result.Stuck
        else
          (match (fp_rat e s x) with
          | (Rat.Rat n d) =>
            (real n d)))
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessThan lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterThan lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLtRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPLessEquals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPGreaterEquals lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (fp_rel FPRel.FPLeRel b a)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsZero expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.ZeroClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsInfinite expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.InfiniteClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNaN expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NaNClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNegative expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NegativeClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsPositive expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.PositiveClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsNormal expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.NormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FPIsSubnormal expr) =>
    (match (eval_with O qa P guarded fuel env expr) with
    | Result.Ok a =>
      (fp_class FPClass.SubnormalClass a)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Tuple es) =>
    (match (eval_list_with O qa P guarded fuel env es) with
    | Result.Ok vs =>
      (Result.Ok (Value.TupleV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.TupleSelect tuple i) =>
    (match (eval_with O qa P guarded fuel env tuple) with
    | Result.Ok t =>
      (match t with
      | (Value.TupleV vs) =>
        (nth vs i)
      | _ =>
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteSet es base) =>
    (match (eval_list_with O qa P guarded fuel env es) with
    | Result.Ok vs =>
      (match (set_insert_all O P fuel List.nil vs) with
      | Result.Ok xs =>
        (Result.Ok (Value.SetV (O.resolve (env_types env) base) xs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetAdd set elem) =>
    (match (eval_set_with O qa P guarded fuel env set) with
    | Result.Ok s =>
      (match (eval_with O qa P guarded fuel env elem) with
      | Result.Ok v =>
        (match (set_insert O P fuel (set_elems s) v) with
        | Result.Ok ys =>
          (Result.Ok (set_with s ys))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ElementOfSet elem set) =>
    (match (eval_with O qa P guarded fuel env elem) with
    | Result.Ok v =>
      (match (eval_set_with O qa P guarded fuel env set) with
      | Result.Ok s =>
        (match (O.set_contains P fuel (set_elems s) v) with
        | Result.Ok in_ =>
          (Result.Ok (Value.BoolV in_))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SubsetOf lhs rhs) =>
    (match (eval_set_with O qa P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set_with O qa P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (O.subset P fuel (set_elems s) (set_elems u)) with
        | Result.Ok sub =>
          (Result.Ok (Value.BoolV sub))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetIntersection lhs rhs) =>
    (match (eval_set_with O qa P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set_with O qa P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) true) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetUnion lhs rhs) =>
    (match (eval_set_with O qa P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set_with O qa P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_insert_all O P fuel (set_elems s) (set_elems u)) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SetDifference lhs rhs) =>
    (match (eval_set_with O qa P guarded fuel env lhs) with
    | Result.Ok s =>
      (match (eval_set_with O qa P guarded fuel env rhs) with
      | Result.Ok u =>
        (match (set_filter O P fuel (set_elems s) (set_elems u) false) with
        | Result.Ok zs =>
          (Result.Ok (set_with s zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteBag es base) =>
    (match (eval_bag_entries_with O qa P guarded fuel env List.nil es) with
    | Result.Ok xs =>
      (Result.Ok (Value.BagV (O.resolve (env_types env) base) xs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagAdd bag elem) =>
    (match (eval_bag_with O qa P guarded fuel env bag) with
    | Result.Ok b =>
      (match (eval_with O qa P guarded fuel env elem) with
      | Result.Ok v =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (match (bag_set O P fuel (bag_entries b) v (n + (1 : Int))) with
          | Result.Ok ys =>
            (Result.Ok (bag_with b ys))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MultiplicityInBag elem bag) =>
    (match (eval_with O qa P guarded fuel env elem) with
    | Result.Ok v =>
      (match (eval_bag_with O qa P guarded fuel env bag) with
      | Result.Ok b =>
        (match (O.bag_get P fuel (bag_entries b) v) with
        | Result.Ok n =>
          (Result.Ok (Value.IntV n))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagIntersection lhs rhs) =>
    (match (eval_bag_with O qa P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag_with O qa P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.IntersectionOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagUnion lhs rhs) =>
    (match (eval_bag_with O qa P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag_with O qa P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_add_all O P fuel (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.BagDifference lhs rhs) =>
    (match (eval_bag_with O qa P guarded fuel env lhs) with
    | Result.Ok b =>
      (match (eval_bag_with O qa P guarded fuel env rhs) with
      | Result.Ok c =>
        (match (bag_merge O P fuel BagOp.DifferenceOp List.nil (bag_entries b) (bag_entries c)) with
        | Result.Ok zs =>
          (Result.Ok (bag_with b zs))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteMap pairs default kt vt) =>
    (match (eval_map_entries_with O qa P guarded fuel env List.nil pairs) with
    | Result.Ok xs =>
      (match (eval_with O qa P guarded fuel env default) with
      | Result.Ok d =>
        (Result.Ok (Value.MapV (O.resolve (env_types env) kt) (O.resolve (env_types env) vt) xs d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapApply map key) =>
    (match (eval_with O qa P guarded fuel env map) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env key) with
      | Result.Ok k =>
        (match m with
        | (Value.MapV _ _ xs d) =>
          (O.map_get P fuel xs k d)
        | _ =>
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapUpdated map key value) =>
    (match (eval_with O qa P guarded fuel env map) with
    | Result.Ok m =>
      (match (eval_with O qa P guarded fuel env key) with
      | Result.Ok k =>
        (match (eval_with O qa P guarded fuel env value) with
        | Result.Ok v =>
          (match m with
          | (Value.MapV kt vt xs d) =>
            (match (map_put O P fuel xs k v) with
            | Result.Ok ys =>
              (Result.Ok (Value.MapV kt vt ys d))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MapMerge mask map1 map2) =>
    (match (eval_set_with O qa P guarded fuel env mask) with
    | Result.Ok ks =>
      (match (eval_with O qa P guarded fuel env map1) with
      | Result.Ok m1 =>
        (match (eval_with O qa P guarded fuel env map2) with
        | Result.Ok m2 =>
          (match m1 with
          | (Value.MapV _ _ xs d1) =>
            (match m2 with
            | (Value.MapV kt vt ys d2) =>
              (match (map_without O P fuel ys (set_elems ks)) with
              | Result.Ok rest =>
                (match (map_take O P fuel rest (set_elems ks) xs d1) with
                | Result.Ok zs =>
                  (Result.Ok (Value.MapV kt vt zs d2))
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | _ =>
              Result.Stuck)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.PropAnd exprs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropOr exprs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropImplies lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropNot expr) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropEquals lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropIf cond thenn elze) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.PropAssume pred body) =>
    (if _h : guarded = true then
      (if _h : (qa (Question.assumption_holds P (capture env pred) pred)) = true then
        (eval_with O qa P guarded fuel env body)
      else
        (if _h : (qa (Question.assumption_fails P (capture env pred) pred)) = true then
          Result.Stuck
        else
          Result.OutOfFuel))
    else
      (eval_with O qa P guarded fuel env body))
  | (Expr.ExtEquals lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtElementOfSet elem set) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | (Expr.ExtSubsetOf lhs rhs) =>
    (Result.Ok (Value.PropV e (capture env e)))
  | Expr.NoTree =>
    Result.Stuck
  | (Expr.Choose res tps args tpe pred) =>
    (match (eval_list_with O qa P guarded fuel env args) with
    | Result.Ok vs =>
      (if _h : fuel ≤ (0 : Int) then
        Result.OutOfFuel
      else
        (match P with
        | (Program.Program _ _ _ is _ _) =>
          (match (lookup_interpretation is res (erase_all (O.resolve_all (env_types env) tps))) with
          | Result.Ok i =>
            (match i with
            | (Interpretation.Interpretation _ _ params body) =>
              (match (bind_all params vs) with
              | Result.Ok bs =>
                (match (eval_with O qa P guarded (fuel - (1 : Int)) (Env.Env List.nil bs) body) with
                | Result.Ok v =>
                  (match (eval_bool_with O qa P guarded fuel (env_bind env res v) pred) with
                  | Result.Ok b =>
                    (if _h : b = true then
                      (Result.Ok v)
                    else
                      Result.Stuck)
                  | Result.Stuck => Result.Stuck
                  | Result.OutOfFuel => Result.OutOfFuel)
                | Result.Stuck => Result.Stuck
                | Result.OutOfFuel => Result.OutOfFuel)
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Require pred body) =>
    (match (eval_bool_with O qa P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_with O qa P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Annotated body) =>
    (eval_with O qa P guarded fuel env body)
  | (Expr.Ensuring body res post) =>
    (match (eval_with O qa P guarded fuel env body) with
    | Result.Ok v =>
      (match (eval_bool_with O qa P guarded fuel (env_bind env res v) post) with
      | Result.Ok b =>
        (if _h : b = true then
          (Result.Ok v)
        else
          Result.Stuck)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Assert pred body) =>
    (match (eval_bool_with O qa P guarded fuel env pred) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_with O qa P guarded fuel env body)
      else
        Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.MatchExpr scrutinee cases) =>
    (match (eval_with O qa P guarded fuel env scrutinee) with
    | Result.Ok v =>
      (eval_cases_with O qa P guarded fuel env v cases Result.Stuck)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Passes in_ out cases) =>
    (match (eval_with O qa P guarded fuel env out) with
    | Result.Ok o =>
      (match (eval_with O qa P guarded fuel env in_) with
      | Result.Ok v =>
        (match (eval_cases_with O qa P guarded fuel env v cases (Result.Ok o)) with
        | Result.Ok r =>
          (match (O.value_eq P fuel o r) with
          | Result.Ok same =>
            (Result.Ok (Value.BoolV same))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMDivision lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (if _h : (zero_divisor b) = true then
          Result.Stuck
        else
          (match a with
          | (Value.IntV x) =>
            (match b with
            | (Value.IntV y) =>
              (Result.Ok (Value.IntV (tdiv x y)))
            | _ =>
              Result.Stuck)
          | _ =>
            (arith_div a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMRemainder lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (if _h : (zero_divisor b) = true then
          Result.Stuck
        else
          (match a with
          | (Value.IntV x) =>
            (match b with
            | (Value.IntV y) =>
              (Result.Ok (Value.IntV (trem x y)))
            | _ =>
              Result.Stuck)
          | _ =>
            (arith_rem a b)))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMShiftLeft lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.ShiftLeftOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMAShiftRight lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.AShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.JVMLShiftRight lhs rhs) =>
    (match (eval_with O qa P guarded fuel env lhs) with
    | Result.Ok a =>
      (match (eval_with O qa P guarded fuel env rhs) with
      | Result.Ok b =>
        (jvm_shift BitOp.LShiftRightOp a b)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.FiniteArray elems) =>
    (match (eval_list_with O qa P guarded fuel env elems) with
    | Result.Ok vs =>
      (Result.Ok (Value.ArrayV vs))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.LargeArray elems default size) =>
    (match (eval_entries_with O qa P guarded fuel env elems) with
    | Result.Ok es =>
      (match (eval_with O qa P guarded fuel env default) with
      | Result.Ok d =>
        (match (eval_index_with O qa P guarded fuel env size) with
        | Result.Ok n =>
          (if _h : n < (0 : Int) then
            Result.Stuck
          else
            (Result.Ok (Value.ArrayV (array_fill (0 : Int) n d es))))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArraySelect array index) =>
    (match (eval_array_with O qa P guarded fuel env array) with
    | Result.Ok vs =>
      (match (eval_index_with O qa P guarded fuel env index) with
      | Result.Ok i =>
        (array_get vs i)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArrayUpdated array index value) =>
    (match (eval_array_with O qa P guarded fuel env array) with
    | Result.Ok vs =>
      (match (eval_index_with O qa P guarded fuel env index) with
      | Result.Ok i =>
        (match (eval_with O qa P guarded fuel env value) with
        | Result.Ok v =>
          (match (array_set vs i v) with
          | Result.Ok ws =>
            (Result.Ok (Value.ArrayV ws))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.ArrayLength array) =>
    (match (eval_array_with O qa P guarded fuel env array) with
    | Result.Ok vs =>
      (Result.Ok (bv true (32 : Int) (values_length vs)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.Decreases body) =>
    (eval_with O qa P guarded fuel env body)
  | (Expr.Max exprs) =>
    (match (eval_list_with O qa P guarded fuel env exprs) with
    | Result.Ok vs =>
      (int_max vs)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Expr.SizedADT c tps args size) =>
    (match (eval_list_with O qa P guarded fuel env args) with
    | Result.Ok vs =>
      (match (eval_with O qa P guarded fuel env size) with
      | Result.Ok n =>
        (construct_with O qa P guarded fuel env c tps vs)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 0)

def eval_list_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result (List Value) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons e rest) =>
    (match (eval_with O qa P guarded fuel env e) with
    | Result.Ok v =>
      (match (eval_list_with O qa P guarded fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons v vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_int_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.IntV i) =>
      (Result.Ok i)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bool_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Bool :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BoolV b) =>
      (Result.Ok b)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def construct_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (c : Id) (tps : List Ty) (vs : List Value) : Result Value :=
  (match P with
  | (Program.Program _ cs ss _ _ _) =>
    (match (lookup_ctor cs c) with
    | Result.Ok k =>
      (match k with
      | (Constructor.Constructor _ s _) =>
        (match (lookup_sort ss s) with
        | Result.Ok srt =>
          (match srt with
          | (ADTSort.Sort _ _ Option.none _) =>
            (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
          | (ADTSort.Sort _ _ (Option.some inv) _) =>
            (match (call_with O qa P guarded fuel inv tps (env_types env) (List.cons (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs) List.nil)) with
            | Result.Ok holds =>
              (match holds with
              | (Value.BoolV true) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | (Value.PropV _ _) =>
                (Result.Ok (Value.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs))
              | _ =>
                Result.Stuck)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, 0, 1)

def eval_and_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV true))
  | (List.cons e rest) =>
    (match (eval_bool_with O qa P guarded fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (eval_and_with O qa P guarded fuel env rest)
      else
        (Result.Ok (Value.BoolV false)))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_or_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List Expr) : Result Value :=
  (match es with
  | List.nil =>
    (Result.Ok (Value.BoolV false))
  | (List.cons e rest) =>
    (match (eval_bool_with O qa P guarded fuel env e) with
    | Result.Ok b =>
      (if _h : b = true then
        (Result.Ok (Value.BoolV true))
      else
        (eval_or_with O qa P guarded fuel env rest))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def apply_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (f : Value) (vs : List Value) : Result Value :=
  (match f with
  | (Value.ClosureV params body (Env.Env tys vars)) =>
    (if _h : fuel ≤ (0 : Int) then
      Result.OutOfFuel
    else
      (match (bind_all (param_ids params) vs) with
      | Result.Ok bs =>
        (eval_with O qa P guarded (fuel - (1 : Int)) (Env.Env tys (append_env bs vars)) body)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
  | _ =>
    Result.Stuck)
termination_by (fuel.toNat, 0, 0)

def eval_rm_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result RoundingMode :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.RoundingModeV rm) =>
      (Result.Ok rm)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_string_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result (List Int) :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.StringV cs) =>
      (Result.Ok cs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_set_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.SetV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bag_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Value :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok v =>
    (match v with
    | (Value.BagV _ _) =>
      (Result.Ok v)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_bag_entries_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List BagEntry) (es : List ExprPair) : Result (List BagEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k c) rest) =>
    (match (eval_with O qa P guarded fuel env k) with
    | Result.Ok v =>
      (match (eval_int_with O qa P guarded fuel env c) with
      | Result.Ok n =>
        (match (bag_set O P fuel acc v n) with
        | Result.Ok acc2 =>
          (eval_bag_entries_with O qa P guarded fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_map_entries_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (acc : List MapEntry) (es : List ExprPair) : Result (List MapEntry) :=
  (match es with
  | List.nil =>
    (Result.Ok acc)
  | (List.cons (ExprPair.ExprPair k v) rest) =>
    (match (eval_with O qa P guarded fuel env k) with
    | Result.Ok kv =>
      (match (eval_with O qa P guarded fuel env v) with
      | Result.Ok vv =>
        (match (map_put O P fuel acc kv vv) with
        | Result.Ok acc2 =>
          (eval_map_entries_with O qa P guarded fuel env acc2 rest)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)

def eval_cases_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (cases : List MatchCase) (none : Result Value) : Result Value :=
  (match cases with
  | List.nil =>
    none
  | (List.cons (MatchCase.MatchCase pat guard rhs) rest) =>
    (match (match_pattern_with O qa P guarded fuel env v pat) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (eval_cases_with O qa P guarded fuel env v rest none)
      | (Option.some bs) =>
        (match env with
        | (Env.Env tys vars) =>
          (let inner := (Env.Env tys (append_env bs vars))
          (match guard with
          | Option.none =>
            (eval_with O qa P guarded fuel inner rhs)
          | (Option.some g) =>
            (match (eval_bool_with O qa P guarded fuel inner g) with
            | Result.Ok b =>
              (if _h : b = true then
                (eval_with O qa P guarded fuel inner rhs)
              else
                (eval_cases_with O qa P guarded fuel env v rest none))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)))))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf cases, 0)

def match_pattern_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (p : Pattern) : Result (Option (List Binding)) :=
  (match p with
  | (Pattern.WildcardPattern b) =>
    (Result.Ok (Option.some (bind_binder b v List.nil)))
  | (Pattern.ADTPattern b c subs) =>
    (match v with
    | (Value.ADTV d _ vs) =>
      (if _h : c = d then
        (match (match_patterns_with O qa P guarded fuel env vs subs) with
        | Result.Ok m =>
          (Result.Ok (add_binder b v m))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      else
        (Result.Ok Option.none))
    | _ =>
      Result.Stuck)
  | (Pattern.TuplePattern b subs) =>
    (match v with
    | (Value.TupleV vs) =>
      (match (match_patterns_with O qa P guarded fuel env vs subs) with
      | Result.Ok m =>
        (Result.Ok (add_binder b v m))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | _ =>
      Result.Stuck)
  | (Pattern.LiteralPattern b lit) =>
    (match (eval_with O qa P guarded fuel env lit) with
    | Result.Ok l =>
      (match (O.value_eq P fuel v l) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok (Option.some (bind_binder b v List.nil)))
        else
          (Result.Ok Option.none))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.AlternativePattern b subs) =>
    (match (match_any_with O qa P guarded fuel env v subs) with
    | Result.Ok any =>
      (if _h : any = true then
        (Result.Ok (Option.some (bind_binder b v List.nil)))
      else
        (Result.Ok Option.none))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.RefinementPattern under x pred) =>
    (match (match_pattern_with O qa P guarded fuel env v under) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (Result.Ok Option.none)
      | (Option.some bs) =>
        (match (eval_bool_with O qa P guarded fuel (env_bind env x v) pred) with
        | Result.Ok b =>
          (if _h : b = true then
            (Result.Ok (Option.some bs))
          else
            (Result.Ok Option.none))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel)
  | (Pattern.UnapplyPattern b recs f tps is_empty is_empty_tps get get_tps subs) =>
    (match (eval_list_with O qa P guarded fuel env recs) with
    | Result.Ok rs =>
      (match (call_with O qa P guarded fuel f tps (env_types env) (append_values rs (List.cons v List.nil))) with
      | Result.Ok u =>
        (match (call_with O qa P guarded fuel is_empty is_empty_tps (env_types env) (List.cons u List.nil)) with
        | Result.Ok e =>
          (match e with
          | (Value.BoolV true) =>
            (Result.Ok Option.none)
          | (Value.BoolV false) =>
            (match (call_with O qa P guarded fuel get get_tps (env_types env) (List.cons u List.nil)) with
            | Result.Ok g =>
              (match (match_patterns_with O qa P guarded fuel env (unapplied g (patterns_length subs)) subs) with
              | Result.Ok m =>
                (Result.Ok (add_binder b v m))
              | Result.Stuck => Result.Stuck
              | Result.OutOfFuel => Result.OutOfFuel)
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          | _ =>
            Result.Stuck)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf p, 0)

def match_any_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (v : Value) (ps : List Pattern) : Result Bool :=
  (match ps with
  | List.nil =>
    (Result.Ok false)
  | (List.cons p rest) =>
    (match (match_pattern_with O qa P guarded fuel env v p) with
    | Result.Ok m =>
      (match m with
      | Option.none =>
        (match_any_with O qa P guarded fuel env v rest)
      | (Option.some _) =>
        (Result.Ok true))
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf ps, 0)

def match_patterns_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (vs : List Value) (ps : List Pattern) : Result (Option (List Binding)) :=
  (match ps with
  | List.nil =>
    (match vs with
    | List.nil =>
      (Result.Ok (Option.some List.nil))
    | _ =>
      Result.Stuck)
  | (List.cons p rest) =>
    (match vs with
    | List.nil =>
      Result.Stuck
    | (List.cons v others) =>
      (match (match_pattern_with O qa P guarded fuel env v p) with
      | Result.Ok m =>
        (match m with
        | Option.none =>
          (Result.Ok Option.none)
        | (Option.some bs) =>
          (match (match_patterns_with O qa P guarded fuel env others rest) with
          | Result.Ok n =>
            (match n with
            | Option.none =>
              (Result.Ok Option.none)
            | (Option.some cs) =>
              (Result.Ok (Option.some (append_env bs cs))))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)))
termination_by (fuel.toNat, sizeOf ps, 0)

def eval_array_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result (List Value) :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok a =>
    (match a with
    | (Value.ArrayV vs) =>
      (Result.Ok vs)
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_index_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (e : Expr) : Result Int :=
  (match (eval_with O qa P guarded fuel env e) with
  | Result.Ok a =>
    (match a with
    | (Value.BVV s w x) =>
      (Result.Ok (bv_int s w x))
    | _ =>
      Result.Stuck)
  | Result.Stuck => Result.Stuck
  | Result.OutOfFuel => Result.OutOfFuel)
termination_by (fuel.toNat, sizeOf e, 1)

def eval_entries_with (O : Oracle) (qa : Question → Bool) (P : Program) (guarded : Bool) (fuel : Int) (env : Env) (es : List ArrayEntry) : Result (List ArrayEntryValue) :=
  (match es with
  | List.nil =>
    (Result.Ok List.nil)
  | (List.cons (ArrayEntry.ArrayEntry i e) rest) =>
    (match (eval_with O qa P guarded fuel env e) with
    | Result.Ok v =>
      (match (eval_entries_with O qa P guarded fuel env rest) with
      | Result.Ok vs =>
        (Result.Ok (List.cons (ArrayEntryValue.ArrayEntryValue i v) vs))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel)
    | Result.Stuck => Result.Stuck
    | Result.OutOfFuel => Result.OutOfFuel))
termination_by (fuel.toNat, sizeOf es, 0)
end

def value_holds_with (O : Oracle) (qa : Question → Bool) (P : Program) (v : Value) : Bool :=
  (match v with
  | (Value.BoolV b) =>
    b
  | (Value.PropV t env) =>
    (qa (Question.prop_holds P env t))
  | _ =>
    false)

def value_fails_with (O : Oracle) (qa : Question → Bool) (P : Program) (v : Value) : Bool :=
  (match v with
  | (Value.BoolV b) =>
    (!b)
  | (Value.PropV t env) =>
    (qa (Question.prop_fails P env t))
  | _ =>
    false)

def all_hold_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons e rest) =>
    ((qa (Question.holds P env e)) && (all_hold_with O qa P env rest)))

def some_holds_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons e rest) =>
    ((qa (Question.holds P env e)) || ((qa (Question.fails P env e)) && (some_holds_with O qa P env rest))))

def some_fails_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    false
  | (List.cons e rest) =>
    ((qa (Question.fails P env e)) || ((qa (Question.holds P env e)) && (some_fails_with O qa P env rest))))

def all_fail_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (es : List Expr) : Bool :=
  (match es with
  | List.nil =>
    true
  | (List.cons e rest) =>
    ((qa (Question.fails P env e)) && (all_fail_with O qa P env rest)))

def all_ext_equal_with (O : Oracle) (qa : Question → Bool) (P : Program) (xs : List Value) (ys : List Value) : Bool :=
  (match xs with
  | List.nil =>
    (match ys with
    | List.nil =>
      true
    | _ =>
      false)
  | (List.cons x rest) =>
    (match ys with
    | List.nil =>
      false
    | (List.cons y more) =>
      ((qa (Question.ext_equal P x y)) && (all_ext_equal_with O qa P rest more))))

def ext_member_with (O : Oracle) (qa : Question → Bool) (P : Program) (xs : List Value) (v : Value) : Bool :=
  (match xs with
  | List.nil =>
    false
  | (List.cons x rest) =>
    ((qa (Question.ext_equal P v x)) || (ext_member_with O qa P rest v)))

def ext_subset_with (O : Oracle) (qa : Question → Bool) (P : Program) (xs : List Value) (ys : List Value) : Bool :=
  (match xs with
  | List.nil =>
    true
  | (List.cons x rest) =>
    ((ext_member_with O qa P ys x) && (ext_subset_with O qa P rest ys)))

def respects_assumption_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (p : Expr) (env2 : Env) (q : Expr) : Bool :=
  ((!(equiv_value (Value.PropV p env) (Value.PropV q env2))) || ((decide ((qa (Question.assumption_holds P env p)) = (qa (Question.assumption_holds P env2 q)))) && (decide ((qa (Question.assumption_fails P env p)) = (qa (Question.assumption_fails P env2 q))))))

def respects_has_type_with (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (x : Id) (v : Value) (tpe : Ty) (env2 : Env) (y : Id) (w : Value) (tpe2 : Ty) : Bool :=
  ((!((equiv_value v w) && (equiv_value (Value.ClosureV (List.cons (Param.Param x tpe) List.nil) Expr.UnitLiteral env) (Value.ClosureV (List.cons (Param.Param y tpe2) List.nil) Expr.UnitLiteral env2)))) || (decide ((qa (Question.has_type P env v tpe)) = (qa (Question.has_type P env2 w tpe2)))))

/-- The oracle's answer to a question. -/
def Oracle.answer (O : Oracle) : Question → Bool
  | Question.has_type P env v t => O.has_type P env v t
  | Question.holds P env prop => O.holds P env prop
  | Question.invariant_holds P f args tenv v => O.invariant_holds P f args tenv v
  | Question.function_has_type P env f from_ to => O.function_has_type P env f from_ to
  | Question.pi_has_type P env f ps to => O.pi_has_type P env f ps to
  | Question.function_terminates P env f from_ => O.function_terminates P env f from_
  | Question.pi_terminates P env f ps => O.pi_terminates P env f ps
  | Question.sigma_has_type P env vs ps to => O.sigma_has_type P env vs ps to
  | Question.have_types P env vs ts => O.have_types P env vs ts
  | Question.params_have_types P env vs ps => O.params_have_types P env vs ps
  | Question.all_have_type P env vs t => O.all_have_type P env vs t
  | Question.bag_has_type P env xs t => O.bag_has_type P env xs t
  | Question.map_has_type P env xs t u => O.map_has_type P env xs t u
  | Question.has_shape P env v t => O.has_shape P env v t
  | Question.function_has_shape P env f from_ to => O.function_has_shape P env f from_ to
  | Question.have_shapes P env vs ts => O.have_shapes P env vs ts
  | Question.all_have_shape P env vs t => O.all_have_shape P env vs t
  | Question.bag_has_shape P env xs t => O.bag_has_shape P env xs t
  | Question.map_has_shape P env xs t u => O.map_has_shape P env xs t u
  | Question.assumption_holds P env prop => O.assumption_holds P env prop
  | Question.assumption_fails P env prop => O.assumption_fails P env prop
  | Question.prop_holds P env t => O.prop_holds P env t
  | Question.prop_fails P env t => O.prop_fails P env t
  | Question.fails P env prop => O.fails P env prop
  | Question.ext_equal P a b => O.ext_equal P a b

/-- A type bound in an environment is smaller than the environment. -/
theorem lookup_type_sizeOf : ∀ {tys : List TypeBinding} {x a : Id} {u : Ty} {uenv : List TypeBinding},
    lookup_type tys x = Option.some (TypeBinding.TypeBinding a u uenv) →
      sizeOf u + sizeOf uenv < sizeOf tys
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | TypeBinding.TypeBinding y t tenv :: rest, x, a, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp
      omega
    · have := lookup_type_sizeOf h
      simp
      omega

theorem env_types_sizeOf (env : Env) : sizeOf (env_types env) < sizeOf env := by
  cases env; simp [env_types]; omega

/-- The definition of `has_type`, which reads a type parameter bound in the environment
through, as the definition of the question about the type it stands for. -/
def Oracle.rhs_has_type (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (v : Value) (t : Ty) : Bool :=
  match t with
  | Ty.IntegerType =>
    (prim_has_type v t)
  | Ty.BooleanType =>
    (prim_has_type v t)
  | Ty.UnitType =>
    (prim_has_type v t)
  | Ty.CharType =>
    (prim_has_type v t)
  | Ty.RealType =>
    (prim_has_type v t)
  | Ty.StringType =>
    (prim_has_type v t)
  | (Ty.BVType s w) =>
    (prim_has_type v t)
  | (Ty.FPType e s) =>
    (prim_has_type v t)
  | Ty.RoundingModeType =>
    (prim_has_type v t)
  | (Ty.TypeParameter x) =>
    (match hm : (lookup_type (env_types env) x) with
    | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
      (O.rhs_has_type qa P (Env.Env uenv List.nil) v u)
    | Option.none =>
      (match v with
      | (Value.IntV _) =>
        true
      | _ =>
        false))
  | (Ty.TupleType ts) =>
    (match v with
    | (Value.TupleV vs) =>
      (qa (Question.have_types P env vs ts))
    | _ =>
      false)
  | (Ty.SetType u) =>
    (match v with
    | (Value.SetV base xs) =>
      ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((qa (Question.all_have_type P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true))))
    | _ =>
      false)
  | (Ty.BagType u) =>
    (match v with
    | (Value.BagV base xs) =>
      ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((qa (Question.bag_has_type P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true))))
    | _ =>
      false)
  | (Ty.MapType u w) =>
    (match v with
    | (Value.MapV kt vt xs d) =>
      (((decide ((erase kt) = (erase (O.resolve (env_types env) u)))) && (decide ((erase vt) = (erase (O.resolve (env_types env) w))))) && ((qa (Question.has_type P env d w)) && ((qa (Question.map_has_type P env xs u w)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true)))))
    | _ =>
      false)
  | (Ty.FunctionType from_ to) =>
    (match v with
    | (Value.ClosureV params _ cenv) =>
      (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (qa (Question.function_has_type P env v from_ to))) && ((qa (Question.function_terminates P env v from_)) && (admitted O P (O.resolve (env_types env) t) v)))
    | _ =>
      false)
  | (Ty.ADTType s args) =>
    (match v with
    | (Value.ADTV c tps vs) =>
      (match P with
      | (Program.Program _ cs ss _ _ _) =>
        (match (lookup_ctor cs c) with
        | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
          (match (lookup_sort ss s) with
          | (Result.Ok (ADTSort.Sort _ tparams inv _)) =>
            (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && ((qa (Question.params_have_types P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs fields)) && (match inv with
            | Option.none =>
              true
            | (Option.some f) =>
              (qa (Question.invariant_holds P f args (env_types env) v)))))
          | _ =>
            false)
        | _ =>
          false))
    | _ =>
      false)
  | (Ty.RefinementType x u prop) =>
    ((qa (Question.has_type P env v u)) && (qa (Question.holds P (env_bind env x v) prop)))
  | Ty.PropType =>
    (match v with
    | (Value.BoolV _) =>
      true
    | (Value.PropV _ _) =>
      true
    | _ =>
      false)
  | (Ty.PiType ps to) =>
    (match v with
    | (Value.ClosureV params _ cenv) =>
      (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (qa (Question.pi_has_type P env v ps to))) && ((qa (Question.pi_terminates P env v ps)) && (admitted O P (O.resolve (env_types env) t) v)))
    | _ =>
      false)
  | (Ty.SigmaType ps to) =>
    (match v with
    | (Value.TupleV vs) =>
      (qa (Question.sigma_has_type P env vs ps to))
    | _ =>
      false)
  | (Ty.ArrayType base) =>
    (match v with
    | (Value.ArrayV vs) =>
      ((qa (Question.all_have_type P env vs base)) && (decide ((values_length vs) < (pow2 (31 : Int)))))
    | _ =>
      false)
termination_by sizeOf env + sizeOf t
decreasing_by
  have h1 := lookup_type_sizeOf hm
  have h2 := env_types_sizeOf env
  simp only [Env.Env.sizeOf_spec, Ty.TypeParameter.sizeOf_spec, List.nil.sizeOf_spec]
  omega

/-- The definition of `has_shape`, which reads a type parameter bound in the environment
through, as the definition of the question about the type it stands for. -/
def Oracle.rhs_has_shape (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (v : Value) (t : Ty) : Bool :=
  match t with
  | Ty.IntegerType =>
    (prim_has_type v t)
  | Ty.BooleanType =>
    (prim_has_type v t)
  | Ty.UnitType =>
    (prim_has_type v t)
  | Ty.CharType =>
    (prim_has_type v t)
  | Ty.RealType =>
    (prim_has_type v t)
  | Ty.StringType =>
    (prim_has_type v t)
  | (Ty.BVType s w) =>
    (prim_has_type v t)
  | (Ty.FPType e s) =>
    (prim_has_type v t)
  | Ty.RoundingModeType =>
    (prim_has_type v t)
  | (Ty.TypeParameter x) =>
    (match hm : (lookup_type (env_types env) x) with
    | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
      (O.rhs_has_shape qa P (Env.Env uenv List.nil) v u)
    | Option.none =>
      (match v with
      | (Value.IntV _) =>
        true
      | _ =>
        false))
  | (Ty.TupleType ts) =>
    (match v with
    | (Value.TupleV vs) =>
      (qa (Question.have_shapes P env vs ts))
    | _ =>
      false)
  | (Ty.SetType u) =>
    (match v with
    | (Value.SetV _ xs) =>
      ((qa (Question.all_have_shape P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true)))
    | _ =>
      false)
  | (Ty.BagType u) =>
    (match v with
    | (Value.BagV _ xs) =>
      ((qa (Question.bag_has_shape P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true)))
    | _ =>
      false)
  | (Ty.MapType u w) =>
    (match v with
    | (Value.MapV _ _ xs d) =>
      ((qa (Question.has_shape P env d w)) && ((qa (Question.map_has_shape P env xs u w)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true))))
    | _ =>
      false)
  | (Ty.FunctionType from_ to) =>
    (match v with
    | (Value.ClosureV params _ cenv) =>
      ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (qa (Question.function_has_shape P env v from_ to))))
    | _ =>
      false)
  | (Ty.ADTType s args) =>
    (match v with
    | (Value.ADTV c tps vs) =>
      (match P with
      | (Program.Program _ cs ss _ _ _) =>
        (match (lookup_ctor cs c) with
        | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
          (match (lookup_sort ss s) with
          | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
            (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && (qa (Question.have_shapes P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs (param_types fields))))
          | _ =>
            false)
        | _ =>
          false))
    | _ =>
      false)
  | (Ty.RefinementType x u prop) =>
    (qa (Question.has_shape P env v u))
  | Ty.PropType =>
    (match v with
    | (Value.BoolV _) =>
      true
    | (Value.PropV _ _) =>
      true
    | _ =>
      false)
  | (Ty.PiType ps to) =>
    (match v with
    | (Value.ClosureV params _ cenv) =>
      ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (qa (Question.function_has_shape P (Env.Env List.nil (env_vars env)) v (erase_params (O.resolve_params (env_types env) ps)) (erase (O.resolve (env_types env) to))))))
    | _ =>
      false)
  | (Ty.SigmaType ps to) =>
    (match v with
    | (Value.TupleV vs) =>
      (qa (Question.have_shapes P (Env.Env List.nil (env_vars env)) vs (append_types (erase_params (O.resolve_params (env_types env) ps)) (List.cons (erase (O.resolve (env_types env) to)) List.nil))))
    | _ =>
      false)
  | (Ty.ArrayType base) =>
    (match v with
    | (Value.ArrayV vs) =>
      ((qa (Question.all_have_shape P env vs base)) && (decide ((values_length vs) < (pow2 (31 : Int)))))
    | _ =>
      false)
termination_by sizeOf env + sizeOf t
decreasing_by
  have h1 := lookup_type_sizeOf hm
  have h2 := env_types_sizeOf env
  simp only [Env.Env.sizeOf_spec, Ty.TypeParameter.sizeOf_spec, List.nil.sizeOf_spec]
  omega

/-- The answer that the definition of a question gives where the questions it asks have the
answers `qa`, and evaluation is that of the oracle, which asks no question. -/
def Oracle.rhsWith (O : Oracle) (qa : Question → Bool) (q : Question) : Bool :=
  match q with
  | Question.has_type P env v t =>
    match t with
    | Ty.IntegerType =>
      (prim_has_type v t)
    | Ty.BooleanType =>
      (prim_has_type v t)
    | Ty.UnitType =>
      (prim_has_type v t)
    | Ty.CharType =>
      (prim_has_type v t)
    | Ty.RealType =>
      (prim_has_type v t)
    | Ty.StringType =>
      (prim_has_type v t)
    | (Ty.BVType s w) =>
      (prim_has_type v t)
    | (Ty.FPType e s) =>
      (prim_has_type v t)
    | Ty.RoundingModeType =>
      (prim_has_type v t)
    | (Ty.TypeParameter x) =>
      (match hm : (lookup_type (env_types env) x) with
      | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
        (O.rhs_has_type qa P (Env.Env uenv List.nil) v u)
      | Option.none =>
        (match v with
        | (Value.IntV _) =>
          true
        | _ =>
          false))
    | (Ty.TupleType ts) =>
      (match v with
      | (Value.TupleV vs) =>
        (qa (Question.have_types P env vs ts))
      | _ =>
        false)
    | (Ty.SetType u) =>
      (match v with
      | (Value.SetV base xs) =>
        ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((qa (Question.all_have_type P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.BagType u) =>
      (match v with
      | (Value.BagV base xs) =>
        ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((qa (Question.bag_has_type P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.MapType u w) =>
      (match v with
      | (Value.MapV kt vt xs d) =>
        (((decide ((erase kt) = (erase (O.resolve (env_types env) u)))) && (decide ((erase vt) = (erase (O.resolve (env_types env) w))))) && ((qa (Question.has_type P env d w)) && ((qa (Question.map_has_type P env xs u w)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true)))))
      | _ =>
        false)
    | (Ty.FunctionType from_ to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (qa (Question.function_has_type P env v from_ to))) && ((qa (Question.function_terminates P env v from_)) && (admitted O P (O.resolve (env_types env) t) v)))
      | _ =>
        false)
    | (Ty.ADTType s args) =>
      (match v with
      | (Value.ADTV c tps vs) =>
        (match P with
        | (Program.Program _ cs ss _ _ _) =>
          (match (lookup_ctor cs c) with
          | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
            (match (lookup_sort ss s) with
            | (Result.Ok (ADTSort.Sort _ tparams inv _)) =>
              (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && ((qa (Question.params_have_types P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs fields)) && (match inv with
              | Option.none =>
                true
              | (Option.some f) =>
                (qa (Question.invariant_holds P f args (env_types env) v)))))
            | _ =>
              false)
          | _ =>
            false))
      | _ =>
        false)
    | (Ty.RefinementType x u prop) =>
      ((qa (Question.has_type P env v u)) && (qa (Question.holds P (env_bind env x v) prop)))
    | Ty.PropType =>
      (match v with
      | (Value.BoolV _) =>
        true
      | (Value.PropV _ _) =>
        true
      | _ =>
        false)
    | (Ty.PiType ps to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (qa (Question.pi_has_type P env v ps to))) && ((qa (Question.pi_terminates P env v ps)) && (admitted O P (O.resolve (env_types env) t) v)))
      | _ =>
        false)
    | (Ty.SigmaType ps to) =>
      (match v with
      | (Value.TupleV vs) =>
        (qa (Question.sigma_has_type P env vs ps to))
      | _ =>
        false)
    | (Ty.ArrayType base) =>
      (match v with
      | (Value.ArrayV vs) =>
        ((qa (Question.all_have_type P env vs base)) && (decide ((values_length vs) < (pow2 (31 : Int)))))
      | _ =>
        false)
  | Question.holds P env prop =>
    (decide (∃ (fuel : Int) (v : Value), ((decide ((eval_with O qa P true fuel env prop) = (Result.Ok v))) && (value_holds_with O qa P v)) = true))
  | Question.invariant_holds P f args tenv v =>
    (decide (∃ (fuel : Int) (r : Value), ((decide ((call_with O qa P true fuel f args tenv (List.cons v List.nil)) = (Result.Ok r))) && (value_holds_with O qa P r)) = true))
  | Question.function_has_type P env f from_ to =>
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(decide ((apply_with O qa P true fuel f vs) = (Result.Ok r)))) || (((!(qa (Question.have_shapes P (Env.Env List.nil (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_))))) || (qa (Question.has_shape P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to))))) && (((!(qa (Question.have_types P (Env.Env List.nil (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_))))) || (qa (Question.has_type P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to))))) && ((!(qa (Question.have_types P env vs from_))) || (qa (Question.has_type P env r to)))))) = true))
  | Question.pi_has_type P env f ps to =>
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value) (bs : List Binding), ((!((decide ((bind_all (param_ids ps) vs) = (Result.Ok bs))) && (decide ((apply_with O qa P true fuel f vs) = (Result.Ok r))))) || (((!(qa (Question.have_shapes P (Env.Env List.nil (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps))))) || (qa (Question.has_shape P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to))))) && (((!(qa (Question.have_types P (Env.Env List.nil (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps))))) || (qa (Question.has_type P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to))))) && ((!(qa (Question.params_have_types P env vs ps))) || (qa (Question.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r to)))))) = true))
  | Question.function_terminates P env f from_ =>
    (match P with
    | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
      true
    | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
      (decide (∀ (vs : List Value), ((!(qa (Question.have_types P env vs from_))) || (decide (∃ (fuel : Int) (r : Value), (decide ((apply_with O qa P true fuel f vs) = (Result.Ok r))) = true))) = true)))
  | Question.pi_terminates P env f ps =>
    (match P with
    | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
      true
    | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
      (decide (∀ (vs : List Value), ((!(qa (Question.params_have_types P env vs ps))) || (decide (∃ (fuel : Int) (r : Value), (decide ((apply_with O qa P true fuel f vs) = (Result.Ok r))) = true))) = true)))
  | Question.sigma_has_type P env vs ps to =>
    (match ps with
    | List.nil =>
      (match vs with
      | (List.cons v List.nil) =>
        (qa (Question.has_type P env v to))
      | _ =>
        false)
    | (List.cons (Param.Param x t) more) =>
      (match vs with
      | (List.cons v rest) =>
        ((qa (Question.has_type P env v t)) && (qa (Question.sigma_has_type P (env_bind env x v) rest more to)))
      | _ =>
        false))
  | Question.have_types P env vs ts =>
    (match vs with
    | List.nil =>
      (match ts with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ts with
      | List.nil =>
        false
      | (List.cons t more) =>
        ((qa (Question.has_type P env v t)) && (qa (Question.have_types P env rest more)))))
  | Question.params_have_types P env vs ps =>
    (match vs with
    | List.nil =>
      (match ps with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ps with
      | List.nil =>
        false
      | (List.cons (Param.Param x t) more) =>
        ((qa (Question.has_type P env v t)) && (qa (Question.params_have_types P (env_bind env x v) rest more)))))
  | Question.all_have_type P env vs t =>
    (match vs with
    | List.nil =>
      true
    | (List.cons v rest) =>
      ((qa (Question.has_type P env v t)) && (qa (Question.all_have_type P env rest t))))
  | Question.bag_has_type P env xs t =>
    (match xs with
    | List.nil =>
      true
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (((decide ((0 : Int) < n)) && (qa (Question.has_type P env x t))) && (qa (Question.bag_has_type P env rest t))))
  | Question.map_has_type P env xs t u =>
    (match xs with
    | List.nil =>
      true
    | (List.cons (MapEntry.MapEntry k v) rest) =>
      (((qa (Question.has_type P env k t)) && (qa (Question.has_type P env v u))) && (qa (Question.map_has_type P env rest t u))))
  | Question.has_shape P env v t =>
    match t with
    | Ty.IntegerType =>
      (prim_has_type v t)
    | Ty.BooleanType =>
      (prim_has_type v t)
    | Ty.UnitType =>
      (prim_has_type v t)
    | Ty.CharType =>
      (prim_has_type v t)
    | Ty.RealType =>
      (prim_has_type v t)
    | Ty.StringType =>
      (prim_has_type v t)
    | (Ty.BVType s w) =>
      (prim_has_type v t)
    | (Ty.FPType e s) =>
      (prim_has_type v t)
    | Ty.RoundingModeType =>
      (prim_has_type v t)
    | (Ty.TypeParameter x) =>
      (match hm : (lookup_type (env_types env) x) with
      | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
        (O.rhs_has_shape qa P (Env.Env uenv List.nil) v u)
      | Option.none =>
        (match v with
        | (Value.IntV _) =>
          true
        | _ =>
          false))
    | (Ty.TupleType ts) =>
      (match v with
      | (Value.TupleV vs) =>
        (qa (Question.have_shapes P env vs ts))
      | _ =>
        false)
    | (Ty.SetType u) =>
      (match v with
      | (Value.SetV _ xs) =>
        ((qa (Question.all_have_shape P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true)))
      | _ =>
        false)
    | (Ty.BagType u) =>
      (match v with
      | (Value.BagV _ xs) =>
        ((qa (Question.bag_has_shape P env xs u)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true)))
      | _ =>
        false)
    | (Ty.MapType u w) =>
      (match v with
      | (Value.MapV _ _ xs d) =>
        ((qa (Question.has_shape P env d w)) && ((qa (Question.map_has_shape P env xs u w)) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.FunctionType from_ to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (qa (Question.function_has_shape P env v from_ to))))
      | _ =>
        false)
    | (Ty.ADTType s args) =>
      (match v with
      | (Value.ADTV c tps vs) =>
        (match P with
        | (Program.Program _ cs ss _ _ _) =>
          (match (lookup_ctor cs c) with
          | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
            (match (lookup_sort ss s) with
            | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
              (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && (qa (Question.have_shapes P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs (param_types fields))))
            | _ =>
              false)
          | _ =>
            false))
      | _ =>
        false)
    | (Ty.RefinementType x u prop) =>
      (qa (Question.has_shape P env v u))
    | Ty.PropType =>
      (match v with
      | (Value.BoolV _) =>
        true
      | (Value.PropV _ _) =>
        true
      | _ =>
        false)
    | (Ty.PiType ps to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (qa (Question.function_has_shape P (Env.Env List.nil (env_vars env)) v (erase_params (O.resolve_params (env_types env) ps)) (erase (O.resolve (env_types env) to))))))
      | _ =>
        false)
    | (Ty.SigmaType ps to) =>
      (match v with
      | (Value.TupleV vs) =>
        (qa (Question.have_shapes P (Env.Env List.nil (env_vars env)) vs (append_types (erase_params (O.resolve_params (env_types env) ps)) (List.cons (erase (O.resolve (env_types env) to)) List.nil))))
      | _ =>
        false)
    | (Ty.ArrayType base) =>
      (match v with
      | (Value.ArrayV vs) =>
        ((qa (Question.all_have_shape P env vs base)) && (decide ((values_length vs) < (pow2 (31 : Int)))))
      | _ =>
        false)
  | Question.function_has_shape P env f from_ to =>
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(decide ((apply_with O qa P true fuel f vs) = (Result.Ok r)))) || ((!(qa (Question.have_shapes P env vs from_))) || (qa (Question.has_shape P env r to)))) = true))
  | Question.have_shapes P env vs ts =>
    (match vs with
    | List.nil =>
      (match ts with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ts with
      | List.nil =>
        false
      | (List.cons t more) =>
        ((qa (Question.has_shape P env v t)) && (qa (Question.have_shapes P env rest more)))))
  | Question.all_have_shape P env vs t =>
    (match vs with
    | List.nil =>
      true
    | (List.cons v rest) =>
      ((qa (Question.has_shape P env v t)) && (qa (Question.all_have_shape P env rest t))))
  | Question.bag_has_shape P env xs t =>
    (match xs with
    | List.nil =>
      true
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (((decide ((0 : Int) < n)) && (qa (Question.has_shape P env x t))) && (qa (Question.bag_has_shape P env rest t))))
  | Question.map_has_shape P env xs t u =>
    (match xs with
    | List.nil =>
      true
    | (List.cons (MapEntry.MapEntry k v) rest) =>
      (((qa (Question.has_shape P env k t)) && (qa (Question.has_shape P env v u))) && (qa (Question.map_has_shape P env rest t u))))
  | Question.assumption_holds P env prop =>
    (decide (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value), ((equiv_chain (Value.PropV prop env) vs (Value.PropV q env2)) && ((decide ((eval_with O qa P true fuel env2 q) = (Result.Ok v))) && (value_holds_with O qa P v))) = true))
  | Question.assumption_fails P env prop =>
    (decide (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value), ((equiv_chain (Value.PropV prop env) vs (Value.PropV q env2)) && ((decide ((eval_with O qa P true fuel env2 q) = (Result.Ok v))) && (value_fails_with O qa P v))) = true))
  | Question.prop_holds P env t =>
    (let cenv := (capture env t)
    (match t with
    | (Expr.Forall params body) =>
      (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(qa (Question.params_have_types P (capture env (Expr.Forall params (Expr.BooleanLiteral true))) vs params))) || (match cenv with
        | (Env.Env tys vars) =>
          (match (bind_all (param_ids params) vs) with
          | (Result.Ok bs) =>
            (((!(decide ((eval_with O qa P true fuel (Env.Env tys (append_env bs vars)) body) = (Result.Ok r)))) || (value_holds_with O qa P r)) && (match P with
            | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
              (decide (∃ (n : Int), (!(decide ((eval_with O qa P true n (Env.Env tys (append_env bs vars)) body) = Result.OutOfFuel))) = true))
            | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
              (qa (Question.holds P (Env.Env tys (append_env bs vars)) body))))
          | _ =>
            false))) = true))
    | (Expr.PropAnd es) =>
      (all_hold_with O qa P cenv es)
    | (Expr.PropOr es) =>
      (some_holds_with O qa P cenv es)
    | (Expr.PropImplies l r) =>
      ((qa (Question.fails P cenv l)) || ((qa (Question.holds P cenv l)) && (qa (Question.holds P cenv r))))
    | (Expr.PropNot a) =>
      (qa (Question.fails P cenv a))
    | (Expr.PropEquals l r) =>
      (((qa (Question.holds P cenv l)) && (qa (Question.holds P cenv r))) || ((qa (Question.fails P cenv l)) && (qa (Question.fails P cenv r))))
    | (Expr.PropIf c a b) =>
      (((qa (Question.holds P cenv c)) && (qa (Question.holds P cenv a))) || ((qa (Question.fails P cenv c)) && (qa (Question.holds P cenv b))))
    | (Expr.ExtEquals l r) =>
      (decide (∃ (fuel : Int) (a : Value) (b : Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok a))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok b)))) && (qa (Question.ext_equal P a b))) = true))
    | (Expr.ExtElementOfSet l r) =>
      (decide (∃ (fuel : Int) (a : Value) (base : Ty) (xs : List Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok a))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok (Value.SetV base xs))))) && (ext_member_with O qa P xs a)) = true))
    | (Expr.ExtSubsetOf l r) =>
      (decide (∃ (fuel : Int) (b1 : Ty) (xs : List Value) (b2 : Ty) (ys : List Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok (Value.SetV b1 xs)))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok (Value.SetV b2 ys))))) && (ext_subset_with O qa P xs ys)) = true))
    | _ =>
      false))
  | Question.prop_fails P env t =>
    (let cenv := (capture env t)
    (match t with
    | (Expr.Forall params body) =>
      (decide (∃ (vs : List Value), ((qa (Question.params_have_types P (capture env (Expr.Forall params (Expr.BooleanLiteral true))) vs params)) && (match cenv with
        | (Env.Env tys vars) =>
          (match (bind_all (param_ids params) vs) with
          | (Result.Ok bs) =>
            (qa (Question.fails P (Env.Env tys (append_env bs vars)) body))
          | _ =>
            false))) = true))
    | (Expr.PropAnd es) =>
      (some_fails_with O qa P cenv es)
    | (Expr.PropOr es) =>
      (all_fail_with O qa P cenv es)
    | (Expr.PropImplies l r) =>
      ((qa (Question.holds P cenv l)) && (qa (Question.fails P cenv r)))
    | (Expr.PropNot a) =>
      (qa (Question.holds P cenv a))
    | (Expr.PropEquals l r) =>
      (((qa (Question.holds P cenv l)) && (qa (Question.fails P cenv r))) || ((qa (Question.fails P cenv l)) && (qa (Question.holds P cenv r))))
    | (Expr.PropIf c a b) =>
      (((qa (Question.holds P cenv c)) && (qa (Question.fails P cenv a))) || ((qa (Question.fails P cenv c)) && (qa (Question.fails P cenv b))))
    | (Expr.ExtEquals l r) =>
      (decide (∃ (fuel : Int) (a : Value) (b : Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok a))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok b)))) && (!(qa (Question.ext_equal P a b)))) = true))
    | (Expr.ExtElementOfSet l r) =>
      (decide (∃ (fuel : Int) (a : Value) (base : Ty) (xs : List Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok a))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok (Value.SetV base xs))))) && (!(ext_member_with O qa P xs a))) = true))
    | (Expr.ExtSubsetOf l r) =>
      (decide (∃ (fuel : Int) (b1 : Ty) (xs : List Value) (b2 : Ty) (ys : List Value), (((decide ((eval_with O qa P true fuel cenv l) = (Result.Ok (Value.SetV b1 xs)))) && (decide ((eval_with O qa P true fuel cenv r) = (Result.Ok (Value.SetV b2 ys))))) && (!(ext_subset_with O qa P xs ys))) = true))
    | _ =>
      false))
  | Question.fails P env prop =>
    (decide (∃ (fuel : Int) (v : Value), ((decide ((eval_with O qa P true fuel env prop) = (Result.Ok v))) && (value_fails_with O qa P v)) = true))
  | Question.ext_equal P a b =>
    (match a with
    | (Value.ClosureV params _ cenv) =>
      (match b with
      | (Value.ClosureV _ _ _) =>
        (match P with
        | (Program.Program _ _ _ _ eq _) =>
          (match eq with
          | FunctionEquality.NoFunctionEquality =>
            false
          | FunctionEquality.ExtensionalEquality =>
            (decide (∀ (vs : List Value), ((!(qa (Question.have_types P (Env.Env List.nil List.nil) vs (erase_all (O.resolve_all (env_types cenv) (param_types params)))))) || ((decide (∀ (fuel : Int) (x : Value), ((!(decide ((apply_with O qa P true fuel a vs) = (Result.Ok x)))) && (!(decide ((apply_with O qa P true fuel b vs) = (Result.Ok x))))) = true)) || (decide (∃ (fuel : Int) (x : Value) (y : Value), (((decide ((apply_with O qa P true fuel a vs) = (Result.Ok x))) && (decide ((apply_with O qa P true fuel b vs) = (Result.Ok y)))) && (qa (Question.ext_equal P x y))) = true)))) = true))))
      | _ =>
        false)
    | (Value.TupleV xs) =>
      (match b with
      | (Value.TupleV ys) =>
        (all_ext_equal_with O qa P xs ys)
      | _ =>
        false)
    | (Value.SetV _ xs) =>
      (match b with
      | (Value.SetV _ ys) =>
        ((ext_subset_with O qa P xs ys) && (ext_subset_with O qa P ys xs))
      | _ =>
        false)
    | (Value.ADTV c _ xs) =>
      (match (sort_equality P c) with
      | (Option.some _) =>
        (decide (∃ (fuel : Int), (decide ((O.value_eq P fuel a b) = (Result.Ok true))) = true))
      | Option.none =>
        (match b with
        | (Value.ADTV d _ ys) =>
          ((decide (c = d)) && (all_ext_equal_with O qa P xs ys))
        | _ =>
          false))
    | _ =>
      (decide (∃ (fuel : Int), (decide ((O.value_eq P fuel a b) = (Result.Ok true))) = true)))

theorem Oracle.rhs_has_type_eq (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (v : Value) (t : Ty) :
    O.rhs_has_type qa P env v t = O.rhsWith qa (Question.has_type P env v t) := by
  rw [Oracle.rhs_has_type.eq_def]; rfl

theorem Oracle.rhs_has_shape_eq (O : Oracle) (qa : Question → Bool) (P : Program) (env : Env) (v : Value) (t : Ty) :
    O.rhs_has_shape qa P env v t = O.rhsWith qa (Question.has_shape P env v t) := by
  rw [Oracle.rhs_has_shape.eq_def]; rfl

/-- `O.detStep D q β`: the definition of `q` gives `β` whatever the answers of the questions
that `D` doesn't answer, where the others have the answers that `D` gives them. -/
def Oracle.detStep (O : Oracle) (D : Question → Bool → Prop) (q : Question) (β : Bool) : Prop :=
  ∀ qa : Question → Bool, (∀ r γ, D r γ → qa r = γ) → O.rhsWith qa q = β

/-- `O.Det q β`: the definition of `q` determines its answer `β`, in finitely many steps, each
of which consults the answers that earlier steps determined, possibly infinitely many. It is
the least relation closed under these steps. -/
def Oracle.Det (O : Oracle) (q : Question) (β : Bool) : Prop :=
  ∀ D : Question → Bool → Prop,
    (∀ q β, (∃ E : Question → Bool → Prop, (∀ r γ, E r γ → D r γ) ∧
      (∀ r γ γ', E r γ → E r γ' → γ = γ') ∧ O.detStep E q β) → D q β) →
    D q β

/-- A question is well-founded when its definition determines its answer. -/
def Oracle.WF (O : Oracle) (q : Question) : Prop := ∃ β, O.Det q β

/-- The oracle `O` with the answers `qa` to the questions. -/
def Oracle.withAnswers (O : Oracle) (qa : Question → Bool) : Oracle :=
  { O with
    has_type := fun P env v t => qa (Question.has_type P env v t),
    holds := fun P env prop => qa (Question.holds P env prop),
    invariant_holds := fun P f args tenv v => qa (Question.invariant_holds P f args tenv v),
    function_has_type := fun P env f from_ to => qa (Question.function_has_type P env f from_ to),
    pi_has_type := fun P env f ps to => qa (Question.pi_has_type P env f ps to),
    function_terminates := fun P env f from_ => qa (Question.function_terminates P env f from_),
    pi_terminates := fun P env f ps => qa (Question.pi_terminates P env f ps),
    sigma_has_type := fun P env vs ps to => qa (Question.sigma_has_type P env vs ps to),
    have_types := fun P env vs ts => qa (Question.have_types P env vs ts),
    params_have_types := fun P env vs ps => qa (Question.params_have_types P env vs ps),
    all_have_type := fun P env vs t => qa (Question.all_have_type P env vs t),
    bag_has_type := fun P env xs t => qa (Question.bag_has_type P env xs t),
    map_has_type := fun P env xs t u => qa (Question.map_has_type P env xs t u),
    has_shape := fun P env v t => qa (Question.has_shape P env v t),
    function_has_shape := fun P env f from_ to => qa (Question.function_has_shape P env f from_ to),
    have_shapes := fun P env vs ts => qa (Question.have_shapes P env vs ts),
    all_have_shape := fun P env vs t => qa (Question.all_have_shape P env vs t),
    bag_has_shape := fun P env xs t => qa (Question.bag_has_shape P env xs t),
    map_has_shape := fun P env xs t u => qa (Question.map_has_shape P env xs t u),
    assumption_holds := fun P env prop => qa (Question.assumption_holds P env prop),
    assumption_fails := fun P env prop => qa (Question.assumption_fails P env prop),
    prop_holds := fun P env t => qa (Question.prop_holds P env t),
    prop_fails := fun P env t => qa (Question.prop_fails P env t),
    fails := fun P env prop => qa (Question.fails P env prop),
    ext_equal := fun P a b => qa (Question.ext_equal P a b) }

/-- The oracle gives each of its functions that isn't a question as the semantics defines it. -/
structure Oracle.SoundRest (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) (a : Value) (b : Value), O.value_eq P fuel a b = (
    match a with
    | (Value.IntV _) =>
      (match b with
      | (Value.IntV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.BoolV _) =>
      (match b with
      | (Value.BoolV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | Value.UnitV =>
      (match b with
      | Value.UnitV =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.CharV _) =>
      (match b with
      | (Value.CharV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.RealV _ _) =>
      (match b with
      | (Value.RealV _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.StringV _) =>
      (match b with
      | (Value.StringV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.BVV _ _ _) =>
      (match b with
      | (Value.BVV _ _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.FPV _ _ _) =>
      (match b with
      | (Value.FPV _ _ _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.RoundingModeV _) =>
      (match b with
      | (Value.RoundingModeV _) =>
        (Result.Ok (decide (a = b)))
      | _ =>
        Result.Stuck)
    | (Value.TupleV xs) =>
      (match b with
      | (Value.TupleV ys) =>
        (O.values_eq P fuel xs ys)
      | _ =>
        Result.Stuck)
    | (Value.ClosureV _ _ _) =>
      Result.Stuck
    | (Value.SetV _ xs) =>
      (match b with
      | (Value.SetV _ ys) =>
        (match (O.subset P fuel xs ys) with
        | Result.Ok sub =>
          (if _h : sub = true then
            (O.subset P fuel ys xs)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | _ =>
        Result.Stuck)
    | (Value.BagV _ xs) =>
      (match b with
      | (Value.BagV _ ys) =>
        (match (O.sub_bag P fuel xs ys) with
        | Result.Ok sub =>
          (if _h : sub = true then
            (O.sub_bag P fuel ys xs)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | _ =>
        Result.Stuck)
    | (Value.MapV _ _ xs d) =>
      (match b with
      | (Value.MapV _ _ ys e) =>
        (match (O.value_eq P fuel d e) with
        | Result.Ok same =>
          (if _h : same = true then
            (match (O.same_entries P fuel xs xs d ys e) with
            | Result.Ok l =>
              (if _h : l = true then
                (O.same_entries P fuel ys xs d ys e)
              else
                (Result.Ok false))
            | Result.Stuck => Result.Stuck
            | Result.OutOfFuel => Result.OutOfFuel)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | _ =>
        Result.Stuck)
    | (Value.ADTV c tps xs) =>
      (match b with
      | (Value.ADTV d _ ys) =>
        (match (sort_equality P c) with
        | (Option.some f) =>
          (match (call O P false fuel f tps List.nil (List.cons a (List.cons b List.nil))) with
          | Result.Ok r =>
            (match r with
            | (Value.BoolV same) =>
              (Result.Ok same)
            | _ =>
              Result.Stuck)
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Option.none =>
          (if _h : c = d then
            (O.values_eq P fuel xs ys)
          else
            (Result.Ok false)))
      | _ =>
        Result.Stuck)
    | (Value.PropV _ _) =>
      Result.Stuck
    | (Value.ArrayV xs) =>
      (match b with
      | (Value.ArrayV ys) =>
        (O.values_eq P fuel xs ys)
      | _ =>
        Result.Stuck)
    )
  values_eq : ∀ (P : Program) (fuel : Int) (xs : List Value) (ys : List Value), O.values_eq P fuel xs ys = (
    (match xs with
    | List.nil =>
      (match ys with
      | List.nil =>
        (Result.Ok true)
      | _ =>
        (Result.Ok false))
    | (List.cons x xr) =>
      (match ys with
      | List.nil =>
        (Result.Ok false)
      | (List.cons y yr) =>
        (match (O.value_eq P fuel x y) with
        | Result.Ok same =>
          (if _h : same = true then
            (O.values_eq P fuel xr yr)
          else
            (Result.Ok false))
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)))
    )
  set_contains : ∀ (P : Program) (fuel : Int) (xs : List Value) (v : Value), O.set_contains P fuel xs v = (
    (match xs with
    | List.nil =>
      (Result.Ok false)
    | (List.cons x rest) =>
      (match (O.value_eq P fuel x v) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok true)
        else
          (O.set_contains P fuel rest v))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  subset : ∀ (P : Program) (fuel : Int) (xs : List Value) (ys : List Value), O.subset P fuel xs ys = (
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons x rest) =>
      (match (O.set_contains P fuel ys x) with
      | Result.Ok in_ =>
        (if _h : in_ = true then
          (O.subset P fuel rest ys)
        else
          (Result.Ok false))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  bag_get : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value), O.bag_get P fuel xs v = (
    (match xs with
    | List.nil =>
      (Result.Ok (0 : Int))
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (match (O.value_eq P fuel x v) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok n)
        else
          (O.bag_get P fuel rest v))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  sub_bag : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (ys : List BagEntry), O.sub_bag P fuel xs ys = (
    (match xs with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (match (O.bag_get P fuel ys x) with
      | Result.Ok m =>
        (if _h : n = m then
          (O.sub_bag P fuel rest ys)
        else
          (Result.Ok false))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  map_get : ∀ (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (d : Value), O.map_get P fuel xs k d = (
    (match xs with
    | List.nil =>
      (Result.Ok d)
    | (List.cons (MapEntry.MapEntry x v) rest) =>
      (match (O.value_eq P fuel x k) with
      | Result.Ok same =>
        (if _h : same = true then
          (Result.Ok v)
        else
          (O.map_get P fuel rest k d))
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  same_entries : ∀ (P : Program) (fuel : Int) (ks : List MapEntry) (xs : List MapEntry) (d : Value) (ys : List MapEntry) (e : Value), O.same_entries P fuel ks xs d ys e = (
    (match ks with
    | List.nil =>
      (Result.Ok true)
    | (List.cons (MapEntry.MapEntry k _) rest) =>
      (match (O.map_get P fuel xs k d) with
      | Result.Ok a =>
        (match (O.map_get P fuel ys k e) with
        | Result.Ok b =>
          (match (O.value_eq P fuel a b) with
          | Result.Ok same =>
            (if _h : same = true then
              (O.same_entries P fuel rest xs d ys e)
            else
              (Result.Ok false))
          | Result.Stuck => Result.Stuck
          | Result.OutOfFuel => Result.OutOfFuel)
        | Result.Stuck => Result.Stuck
        | Result.OutOfFuel => Result.OutOfFuel)
      | Result.Stuck => Result.Stuck
      | Result.OutOfFuel => Result.OutOfFuel))
    )
  resolve : ∀ (tenv : List TypeBinding) (t : Ty), O.resolve tenv t = (
    match t with
    | Ty.IntegerType =>
      t
    | Ty.BooleanType =>
      t
    | Ty.UnitType =>
      t
    | Ty.CharType =>
      t
    | Ty.RealType =>
      t
    | Ty.StringType =>
      t
    | (Ty.BVType _ _) =>
      t
    | (Ty.FPType _ _) =>
      t
    | Ty.RoundingModeType =>
      t
    | (Ty.TypeParameter x) =>
      (match (lookup_type tenv x) with
      | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
        (O.resolve uenv u)
      | Option.none =>
        t)
    | (Ty.TupleType ts) =>
      (Ty.TupleType (O.resolve_all tenv ts))
    | (Ty.SetType u) =>
      (Ty.SetType (O.resolve tenv u))
    | (Ty.BagType u) =>
      (Ty.BagType (O.resolve tenv u))
    | (Ty.MapType u w) =>
      (Ty.MapType (O.resolve tenv u) (O.resolve tenv w))
    | (Ty.FunctionType ts u) =>
      (Ty.FunctionType (O.resolve_all tenv ts) (O.resolve tenv u))
    | (Ty.ADTType s ts) =>
      (Ty.ADTType s (O.resolve_all tenv ts))
    | (Ty.RefinementType x u prop) =>
      (Ty.RefinementType x (O.resolve tenv u) prop)
    | Ty.PropType =>
      t
    | (Ty.PiType ps u) =>
      (Ty.PiType (O.resolve_params tenv ps) (O.resolve tenv u))
    | (Ty.SigmaType ps u) =>
      (Ty.SigmaType (O.resolve_params tenv ps) (O.resolve tenv u))
    | (Ty.ArrayType base) =>
      (Ty.ArrayType (O.resolve tenv base))
    )
  resolve_params : ∀ (tenv : List TypeBinding) (ps : List Param), O.resolve_params tenv ps = (
    (match ps with
    | List.nil =>
      List.nil
    | (List.cons (Param.Param x t) rest) =>
      (List.cons (Param.Param x (O.resolve tenv t)) (O.resolve_params tenv rest)))
    )
  resolve_all : ∀ (tenv : List TypeBinding) (ts : List Ty), O.resolve_all tenv ts = (
    (match ts with
    | List.nil =>
      List.nil
    | (List.cons t rest) =>
      (List.cons (O.resolve tenv t) (O.resolve_all tenv rest)))
    )

/-- The oracle gives each of its functions as the semantics defines it, and answers each
question of `W` as the semantics defines it. -/
structure Oracle.SoundOn (O : Oracle) (W : Question → Prop) : Prop extends Oracle.SoundRest O where
  has_type : ∀ (P : Program) (env : Env) (v : Value) (t : Ty), W (Question.has_type P env v t) → O.has_type P env v t = (
    match t with
    | Ty.IntegerType =>
      (prim_has_type v t)
    | Ty.BooleanType =>
      (prim_has_type v t)
    | Ty.UnitType =>
      (prim_has_type v t)
    | Ty.CharType =>
      (prim_has_type v t)
    | Ty.RealType =>
      (prim_has_type v t)
    | Ty.StringType =>
      (prim_has_type v t)
    | (Ty.BVType s w) =>
      (prim_has_type v t)
    | (Ty.FPType e s) =>
      (prim_has_type v t)
    | Ty.RoundingModeType =>
      (prim_has_type v t)
    | (Ty.TypeParameter x) =>
      (match (lookup_type (env_types env) x) with
      | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
        (O.has_type P (Env.Env uenv List.nil) v u)
      | Option.none =>
        (match v with
        | (Value.IntV _) =>
          true
        | _ =>
          false))
    | (Ty.TupleType ts) =>
      (match v with
      | (Value.TupleV vs) =>
        (O.have_types P env vs ts)
      | _ =>
        false)
    | (Ty.SetType u) =>
      (match v with
      | (Value.SetV base xs) =>
        ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((O.all_have_type P env xs u) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.BagType u) =>
      (match v with
      | (Value.BagV base xs) =>
        ((decide ((erase base) = (erase (O.resolve (env_types env) u)))) && ((O.bag_has_type P env xs u) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.MapType u w) =>
      (match v with
      | (Value.MapV kt vt xs d) =>
        (((decide ((erase kt) = (erase (O.resolve (env_types env) u)))) && (decide ((erase vt) = (erase (O.resolve (env_types env) w))))) && ((O.has_type P env d w) && ((O.map_has_type P env xs u w) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true)))))
      | _ =>
        false)
    | (Ty.FunctionType from_ to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (O.function_has_type P env v from_ to)) && ((O.function_terminates P env v from_) && (admitted O P (O.resolve (env_types env) t) v)))
      | _ =>
        false)
    | (Ty.ADTType s args) =>
      (match v with
      | (Value.ADTV c tps vs) =>
        (match P with
        | (Program.Program _ cs ss _ _ _) =>
          (match (lookup_ctor cs c) with
          | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
            (match (lookup_sort ss s) with
            | (Result.Ok (ADTSort.Sort _ tparams inv _)) =>
              (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && ((O.params_have_types P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs fields) && (match inv with
              | Option.none =>
                true
              | (Option.some f) =>
                (O.invariant_holds P f args (env_types env) v))))
            | _ =>
              false)
          | _ =>
            false))
      | _ =>
        false)
    | (Ty.RefinementType x u prop) =>
      ((O.has_type P env v u) && (O.holds P (env_bind env x v) prop))
    | Ty.PropType =>
      (match v with
      | (Value.BoolV _) =>
        true
      | (Value.PropV _ _) =>
        true
      | _ =>
        false)
    | (Ty.PiType ps to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        (((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (O.pi_has_type P env v ps to)) && ((O.pi_terminates P env v ps) && (admitted O P (O.resolve (env_types env) t) v)))
      | _ =>
        false)
    | (Ty.SigmaType ps to) =>
      (match v with
      | (Value.TupleV vs) =>
        (O.sigma_has_type P env vs ps to)
      | _ =>
        false)
    | (Ty.ArrayType base) =>
      (match v with
      | (Value.ArrayV vs) =>
        ((O.all_have_type P env vs base) && (decide ((values_length vs) < (pow2 (31 : Int)))))
      | _ =>
        false)
    )
  holds : ∀ (P : Program) (env : Env) (prop : Expr), W (Question.holds P env prop) → O.holds P env prop = (
    (decide (∃ (fuel : Int) (v : Value), ((decide ((eval O P true fuel env prop) = (Result.Ok v))) && (value_holds O P v)) = true))
    )
  invariant_holds : ∀ (P : Program) (f : Id) (args : List Ty) (tenv : List TypeBinding) (v : Value), W (Question.invariant_holds P f args tenv v) → O.invariant_holds P f args tenv v = (
    (decide (∃ (fuel : Int) (r : Value), ((decide ((call O P true fuel f args tenv (List.cons v List.nil)) = (Result.Ok r))) && (value_holds O P r)) = true))
    )
  function_has_type : ∀ (P : Program) (env : Env) (f : Value) (from_ : List Ty) (to : Ty), W (Question.function_has_type P env f from_ to) → O.function_has_type P env f from_ to = (
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(decide ((apply O P true fuel f vs) = (Result.Ok r)))) || (((!(O.have_shapes P (Env.Env List.nil (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_)))) || (O.has_shape P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to)))) && (((!(O.have_types P (Env.Env List.nil (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_)))) || (O.has_type P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to)))) && ((!(O.have_types P env vs from_)) || (O.has_type P env r to))))) = true))
    )
  pi_has_type : ∀ (P : Program) (env : Env) (f : Value) (ps : List Param) (to : Ty), W (Question.pi_has_type P env f ps to) → O.pi_has_type P env f ps to = (
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value) (bs : List Binding), ((!((decide ((bind_all (param_ids ps) vs) = (Result.Ok bs))) && (decide ((apply O P true fuel f vs) = (Result.Ok r))))) || (((!(O.have_shapes P (Env.Env List.nil (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)))) || (O.has_shape P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to)))) && (((!(O.have_types P (Env.Env List.nil (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps)))) || (O.has_type P (Env.Env List.nil (env_vars env)) r (erase (O.resolve (env_types env) to)))) && ((!(O.params_have_types P env vs ps)) || (O.has_type P (Env.Env (env_types env) (append_env bs (env_vars env))) r to))))) = true))
    )
  function_terminates : ∀ (P : Program) (env : Env) (f : Value) (from_ : List Ty), W (Question.function_terminates P env f from_) → O.function_terminates P env f from_ = (
    (match P with
    | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
      true
    | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
      (decide (∀ (vs : List Value), ((!(O.have_types P env vs from_)) || (decide (∃ (fuel : Int) (r : Value), (decide ((apply O P true fuel f vs) = (Result.Ok r))) = true))) = true)))
    )
  pi_terminates : ∀ (P : Program) (env : Env) (f : Value) (ps : List Param), W (Question.pi_terminates P env f ps) → O.pi_terminates P env f ps = (
    (match P with
    | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
      true
    | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
      (decide (∀ (vs : List Value), ((!(O.params_have_types P env vs ps)) || (decide (∃ (fuel : Int) (r : Value), (decide ((apply O P true fuel f vs) = (Result.Ok r))) = true))) = true)))
    )
  sigma_has_type : ∀ (P : Program) (env : Env) (vs : List Value) (ps : List Param) (to : Ty), W (Question.sigma_has_type P env vs ps to) → O.sigma_has_type P env vs ps to = (
    (match ps with
    | List.nil =>
      (match vs with
      | (List.cons v List.nil) =>
        (O.has_type P env v to)
      | _ =>
        false)
    | (List.cons (Param.Param x t) more) =>
      (match vs with
      | (List.cons v rest) =>
        ((O.has_type P env v t) && (O.sigma_has_type P (env_bind env x v) rest more to))
      | _ =>
        false))
    )
  have_types : ∀ (P : Program) (env : Env) (vs : List Value) (ts : List Ty), W (Question.have_types P env vs ts) → O.have_types P env vs ts = (
    (match vs with
    | List.nil =>
      (match ts with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ts with
      | List.nil =>
        false
      | (List.cons t more) =>
        ((O.has_type P env v t) && (O.have_types P env rest more))))
    )
  params_have_types : ∀ (P : Program) (env : Env) (vs : List Value) (ps : List Param), W (Question.params_have_types P env vs ps) → O.params_have_types P env vs ps = (
    (match vs with
    | List.nil =>
      (match ps with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ps with
      | List.nil =>
        false
      | (List.cons (Param.Param x t) more) =>
        ((O.has_type P env v t) && (O.params_have_types P (env_bind env x v) rest more))))
    )
  all_have_type : ∀ (P : Program) (env : Env) (vs : List Value) (t : Ty), W (Question.all_have_type P env vs t) → O.all_have_type P env vs t = (
    (match vs with
    | List.nil =>
      true
    | (List.cons v rest) =>
      ((O.has_type P env v t) && (O.all_have_type P env rest t)))
    )
  bag_has_type : ∀ (P : Program) (env : Env) (xs : List BagEntry) (t : Ty), W (Question.bag_has_type P env xs t) → O.bag_has_type P env xs t = (
    (match xs with
    | List.nil =>
      true
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (((decide ((0 : Int) < n)) && (O.has_type P env x t)) && (O.bag_has_type P env rest t)))
    )
  map_has_type : ∀ (P : Program) (env : Env) (xs : List MapEntry) (t : Ty) (u : Ty), W (Question.map_has_type P env xs t u) → O.map_has_type P env xs t u = (
    (match xs with
    | List.nil =>
      true
    | (List.cons (MapEntry.MapEntry k v) rest) =>
      (((O.has_type P env k t) && (O.has_type P env v u)) && (O.map_has_type P env rest t u)))
    )
  has_shape : ∀ (P : Program) (env : Env) (v : Value) (t : Ty), W (Question.has_shape P env v t) → O.has_shape P env v t = (
    match t with
    | Ty.IntegerType =>
      (prim_has_type v t)
    | Ty.BooleanType =>
      (prim_has_type v t)
    | Ty.UnitType =>
      (prim_has_type v t)
    | Ty.CharType =>
      (prim_has_type v t)
    | Ty.RealType =>
      (prim_has_type v t)
    | Ty.StringType =>
      (prim_has_type v t)
    | (Ty.BVType s w) =>
      (prim_has_type v t)
    | (Ty.FPType e s) =>
      (prim_has_type v t)
    | Ty.RoundingModeType =>
      (prim_has_type v t)
    | (Ty.TypeParameter x) =>
      (match (lookup_type (env_types env) x) with
      | (Option.some (TypeBinding.TypeBinding _ u uenv)) =>
        (O.has_shape P (Env.Env uenv List.nil) v u)
      | Option.none =>
        (match v with
        | (Value.IntV _) =>
          true
        | _ =>
          false))
    | (Ty.TupleType ts) =>
      (match v with
      | (Value.TupleV vs) =>
        (O.have_shapes P env vs ts)
      | _ =>
        false)
    | (Ty.SetType u) =>
      (match v with
      | (Value.SetV _ xs) =>
        ((O.all_have_shape P env xs u) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel xs) = (Result.Ok true))) = true)))
      | _ =>
        false)
    | (Ty.BagType u) =>
      (match v with
      | (Value.BagV _ xs) =>
        ((O.bag_has_shape P env xs u) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (bag_elems xs)) = (Result.Ok true))) = true)))
      | _ =>
        false)
    | (Ty.MapType u w) =>
      (match v with
      | (Value.MapV _ _ xs d) =>
        ((O.has_shape P env d w) && ((O.map_has_shape P env xs u w) && (decide (∃ (fuel : Int), (decide ((distinct_values O P fuel (map_keys xs)) = (Result.Ok true))) = true))))
      | _ =>
        false)
    | (Ty.FunctionType from_ to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_all (O.resolve_all (env_types env) from_)))) && (O.function_has_shape P env v from_ to)))
      | _ =>
        false)
    | (Ty.ADTType s args) =>
      (match v with
      | (Value.ADTV c tps vs) =>
        (match P with
        | (Program.Program _ cs ss _ _ _) =>
          (match (lookup_ctor cs c) with
          | (Result.Ok (Constructor.Constructor _ s2 fields)) =>
            (match (lookup_sort ss s) with
            | (Result.Ok (ADTSort.Sort _ tparams _ _)) =>
              (((decide (s = s2)) && (decide (tps = (erase_all (O.resolve_all (env_types env) args))))) && (O.have_shapes P (Env.Env (bind_types tparams args (env_types env)) List.nil) vs (param_types fields)))
            | _ =>
              false)
          | _ =>
            false))
      | _ =>
        false)
    | (Ty.RefinementType x u prop) =>
      (O.has_shape P env v u)
    | Ty.PropType =>
      (match v with
      | (Value.BoolV _) =>
        true
      | (Value.PropV _ _) =>
        true
      | _ =>
        false)
    | (Ty.PiType ps to) =>
      (match v with
      | (Value.ClosureV params _ cenv) =>
        ((admitted O P (O.resolve (env_types env) t) v) && ((decide ((erase_all (O.resolve_all (env_types cenv) (param_types params))) = (erase_params (O.resolve_params (env_types env) ps)))) && (O.function_has_shape P (Env.Env List.nil (env_vars env)) v (erase_params (O.resolve_params (env_types env) ps)) (erase (O.resolve (env_types env) to)))))
      | _ =>
        false)
    | (Ty.SigmaType ps to) =>
      (match v with
      | (Value.TupleV vs) =>
        (O.have_shapes P (Env.Env List.nil (env_vars env)) vs (append_types (erase_params (O.resolve_params (env_types env) ps)) (List.cons (erase (O.resolve (env_types env) to)) List.nil)))
      | _ =>
        false)
    | (Ty.ArrayType base) =>
      (match v with
      | (Value.ArrayV vs) =>
        ((O.all_have_shape P env vs base) && (decide ((values_length vs) < (pow2 (31 : Int)))))
      | _ =>
        false)
    )
  function_has_shape : ∀ (P : Program) (env : Env) (f : Value) (from_ : List Ty) (to : Ty), W (Question.function_has_shape P env f from_ to) → O.function_has_shape P env f from_ to = (
    (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(decide ((apply O P true fuel f vs) = (Result.Ok r)))) || ((!(O.have_shapes P env vs from_)) || (O.has_shape P env r to))) = true))
    )
  have_shapes : ∀ (P : Program) (env : Env) (vs : List Value) (ts : List Ty), W (Question.have_shapes P env vs ts) → O.have_shapes P env vs ts = (
    (match vs with
    | List.nil =>
      (match ts with
      | List.nil =>
        true
      | _ =>
        false)
    | (List.cons v rest) =>
      (match ts with
      | List.nil =>
        false
      | (List.cons t more) =>
        ((O.has_shape P env v t) && (O.have_shapes P env rest more))))
    )
  all_have_shape : ∀ (P : Program) (env : Env) (vs : List Value) (t : Ty), W (Question.all_have_shape P env vs t) → O.all_have_shape P env vs t = (
    (match vs with
    | List.nil =>
      true
    | (List.cons v rest) =>
      ((O.has_shape P env v t) && (O.all_have_shape P env rest t)))
    )
  bag_has_shape : ∀ (P : Program) (env : Env) (xs : List BagEntry) (t : Ty), W (Question.bag_has_shape P env xs t) → O.bag_has_shape P env xs t = (
    (match xs with
    | List.nil =>
      true
    | (List.cons (BagEntry.BagEntry x n) rest) =>
      (((decide ((0 : Int) < n)) && (O.has_shape P env x t)) && (O.bag_has_shape P env rest t)))
    )
  map_has_shape : ∀ (P : Program) (env : Env) (xs : List MapEntry) (t : Ty) (u : Ty), W (Question.map_has_shape P env xs t u) → O.map_has_shape P env xs t u = (
    (match xs with
    | List.nil =>
      true
    | (List.cons (MapEntry.MapEntry k v) rest) =>
      (((O.has_shape P env k t) && (O.has_shape P env v u)) && (O.map_has_shape P env rest t u)))
    )
  assumption_holds : ∀ (P : Program) (env : Env) (prop : Expr), W (Question.assumption_holds P env prop) → O.assumption_holds P env prop = (
    (decide (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value), ((equiv_chain (Value.PropV prop env) vs (Value.PropV q env2)) && ((decide ((eval O P true fuel env2 q) = (Result.Ok v))) && (value_holds O P v))) = true))
    )
  assumption_fails : ∀ (P : Program) (env : Env) (prop : Expr), W (Question.assumption_fails P env prop) → O.assumption_fails P env prop = (
    (decide (∃ (vs : List Value) (env2 : Env) (q : Expr) (fuel : Int) (v : Value), ((equiv_chain (Value.PropV prop env) vs (Value.PropV q env2)) && ((decide ((eval O P true fuel env2 q) = (Result.Ok v))) && (value_fails O P v))) = true))
    )
  prop_holds : ∀ (P : Program) (env : Env) (t : Expr), W (Question.prop_holds P env t) → O.prop_holds P env t = (
    (let cenv := (capture env t)
    (match t with
    | (Expr.Forall params body) =>
      (decide (∀ (vs : List Value) (fuel : Int) (r : Value), ((!(O.params_have_types P (capture env (Expr.Forall params (Expr.BooleanLiteral true))) vs params)) || (match cenv with
        | (Env.Env tys vars) =>
          (match (bind_all (param_ids params) vs) with
          | (Result.Ok bs) =>
            (((!(decide ((eval O P true fuel (Env.Env tys (append_env bs vars)) body) = (Result.Ok r)))) || (value_holds O P r)) && (match P with
            | (Program.Program _ _ _ _ _ FunctionTypes.PartialFunctions) =>
              (decide (∃ (n : Int), (!(decide ((eval O P true n (Env.Env tys (append_env bs vars)) body) = Result.OutOfFuel))) = true))
            | (Program.Program _ _ _ _ _ FunctionTypes.TotalFunctions) =>
              (O.holds P (Env.Env tys (append_env bs vars)) body)))
          | _ =>
            false))) = true))
    | (Expr.PropAnd es) =>
      (all_hold O P cenv es)
    | (Expr.PropOr es) =>
      (some_holds O P cenv es)
    | (Expr.PropImplies l r) =>
      ((O.fails P cenv l) || ((O.holds P cenv l) && (O.holds P cenv r)))
    | (Expr.PropNot a) =>
      (O.fails P cenv a)
    | (Expr.PropEquals l r) =>
      (((O.holds P cenv l) && (O.holds P cenv r)) || ((O.fails P cenv l) && (O.fails P cenv r)))
    | (Expr.PropIf c a b) =>
      (((O.holds P cenv c) && (O.holds P cenv a)) || ((O.fails P cenv c) && (O.holds P cenv b)))
    | (Expr.ExtEquals l r) =>
      (decide (∃ (fuel : Int) (a : Value) (b : Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok a))) && (decide ((eval O P true fuel cenv r) = (Result.Ok b)))) && (O.ext_equal P a b)) = true))
    | (Expr.ExtElementOfSet l r) =>
      (decide (∃ (fuel : Int) (a : Value) (base : Ty) (xs : List Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok a))) && (decide ((eval O P true fuel cenv r) = (Result.Ok (Value.SetV base xs))))) && (ext_member O P xs a)) = true))
    | (Expr.ExtSubsetOf l r) =>
      (decide (∃ (fuel : Int) (b1 : Ty) (xs : List Value) (b2 : Ty) (ys : List Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok (Value.SetV b1 xs)))) && (decide ((eval O P true fuel cenv r) = (Result.Ok (Value.SetV b2 ys))))) && (ext_subset O P xs ys)) = true))
    | _ =>
      false))
    )
  prop_fails : ∀ (P : Program) (env : Env) (t : Expr), W (Question.prop_fails P env t) → O.prop_fails P env t = (
    (let cenv := (capture env t)
    (match t with
    | (Expr.Forall params body) =>
      (decide (∃ (vs : List Value), ((O.params_have_types P (capture env (Expr.Forall params (Expr.BooleanLiteral true))) vs params) && (match cenv with
        | (Env.Env tys vars) =>
          (match (bind_all (param_ids params) vs) with
          | (Result.Ok bs) =>
            (O.fails P (Env.Env tys (append_env bs vars)) body)
          | _ =>
            false))) = true))
    | (Expr.PropAnd es) =>
      (some_fails O P cenv es)
    | (Expr.PropOr es) =>
      (all_fail O P cenv es)
    | (Expr.PropImplies l r) =>
      ((O.holds P cenv l) && (O.fails P cenv r))
    | (Expr.PropNot a) =>
      (O.holds P cenv a)
    | (Expr.PropEquals l r) =>
      (((O.holds P cenv l) && (O.fails P cenv r)) || ((O.fails P cenv l) && (O.holds P cenv r)))
    | (Expr.PropIf c a b) =>
      (((O.holds P cenv c) && (O.fails P cenv a)) || ((O.fails P cenv c) && (O.fails P cenv b)))
    | (Expr.ExtEquals l r) =>
      (decide (∃ (fuel : Int) (a : Value) (b : Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok a))) && (decide ((eval O P true fuel cenv r) = (Result.Ok b)))) && (!(O.ext_equal P a b))) = true))
    | (Expr.ExtElementOfSet l r) =>
      (decide (∃ (fuel : Int) (a : Value) (base : Ty) (xs : List Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok a))) && (decide ((eval O P true fuel cenv r) = (Result.Ok (Value.SetV base xs))))) && (!(ext_member O P xs a))) = true))
    | (Expr.ExtSubsetOf l r) =>
      (decide (∃ (fuel : Int) (b1 : Ty) (xs : List Value) (b2 : Ty) (ys : List Value), (((decide ((eval O P true fuel cenv l) = (Result.Ok (Value.SetV b1 xs)))) && (decide ((eval O P true fuel cenv r) = (Result.Ok (Value.SetV b2 ys))))) && (!(ext_subset O P xs ys))) = true))
    | _ =>
      false))
    )
  fails : ∀ (P : Program) (env : Env) (prop : Expr), W (Question.fails P env prop) → O.fails P env prop = (
    (decide (∃ (fuel : Int) (v : Value), ((decide ((eval O P true fuel env prop) = (Result.Ok v))) && (value_fails O P v)) = true))
    )
  ext_equal : ∀ (P : Program) (a : Value) (b : Value), W (Question.ext_equal P a b) → O.ext_equal P a b = (
    (match a with
    | (Value.ClosureV params _ cenv) =>
      (match b with
      | (Value.ClosureV _ _ _) =>
        (match P with
        | (Program.Program _ _ _ _ eq _) =>
          (match eq with
          | FunctionEquality.NoFunctionEquality =>
            false
          | FunctionEquality.ExtensionalEquality =>
            (decide (∀ (vs : List Value), ((!(O.have_types P (Env.Env List.nil List.nil) vs (erase_all (O.resolve_all (env_types cenv) (param_types params))))) || ((decide (∀ (fuel : Int) (x : Value), ((!(decide ((apply O P true fuel a vs) = (Result.Ok x)))) && (!(decide ((apply O P true fuel b vs) = (Result.Ok x))))) = true)) || (decide (∃ (fuel : Int) (x : Value) (y : Value), (((decide ((apply O P true fuel a vs) = (Result.Ok x))) && (decide ((apply O P true fuel b vs) = (Result.Ok y)))) && (O.ext_equal P x y)) = true)))) = true))))
      | _ =>
        false)
    | (Value.TupleV xs) =>
      (match b with
      | (Value.TupleV ys) =>
        (all_ext_equal O P xs ys)
      | _ =>
        false)
    | (Value.SetV _ xs) =>
      (match b with
      | (Value.SetV _ ys) =>
        ((ext_subset O P xs ys) && (ext_subset O P ys xs))
      | _ =>
        false)
    | (Value.ADTV c _ xs) =>
      (match (sort_equality P c) with
      | (Option.some _) =>
        (decide (∃ (fuel : Int), (decide ((O.value_eq P fuel a b) = (Result.Ok true))) = true))
      | Option.none =>
        (match b with
        | (Value.ADTV d _ ys) =>
          ((decide (c = d)) && (all_ext_equal O P xs ys))
        | _ =>
          false))
    | _ =>
      (decide (∃ (fuel : Int), (decide ((O.value_eq P fuel a b) = (Result.Ok true))) = true)))
    )

/-- The oracle gives each of its functions as the semantics defines it, and answers each
well-founded question as the semantics defines it. -/
abbrev Oracle.Sound (O : Oracle) : Prop := O.SoundOn O.WF

/-- The oracle gives the same answers on equivalent values. -/
structure Oracle.Respects (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) (a : Value) (b : Value) (a2 : Value) (b2 : Value), respects_value_eq O P fuel a b a2 b2 = true
  set_contains : ∀ (P : Program) (fuel : Int) (xs : List Value) (v : Value) (ys : List Value) (w : Value), respects_set_contains O P fuel xs v ys w = true
  subset : ∀ (P : Program) (fuel : Int) (xs : List Value) (ys : List Value) (xs2 : List Value) (ys2 : List Value), respects_subset O P fuel xs ys xs2 ys2 = true
  bag_get : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (ys : List BagEntry) (w : Value), respects_bag_get O P fuel xs v ys w = true
  map_get : ∀ (P : Program) (fuel : Int) (xs : List MapEntry) (k : Value) (d : Value) (ys : List MapEntry) (l : Value) (e : Value), respects_map_get O P fuel xs k d ys l e = true
  resolve : ∀ (tys1 : List TypeBinding) (t : Ty) (tys2 : List TypeBinding) (u : Ty), respects_resolve O tys1 t tys2 u = true
  resolve_all : ∀ (tys1 : List TypeBinding) (ts : List Ty) (tys2 : List TypeBinding) (us : List Ty), respects_resolve_all O tys1 ts tys2 us = true
  assumption : ∀ (P : Program) (env : Env) (p : Expr) (env2 : Env) (q : Expr), respects_assumption O P env p env2 q = true
  admits : ∀ (P : Program) (t : Ty) (v : Value) (w : Value), respects_admits O P t v w = true
  has_type : ∀ (P : Program) (env : Env) (x : Id) (v : Value) (tpe : Ty) (env2 : Env) (y : Id) (w : Value) (tpe2 : Ty), respects_has_type O P env x v tpe env2 y w tpe2 = true

end

end Stainless.Semantics
