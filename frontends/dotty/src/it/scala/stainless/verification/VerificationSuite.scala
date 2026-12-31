/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import org.scalatest.*
import stainless.Utils.Solver

class VerificationSuite extends VerificationComponentTestSuite {
  private val solvers = Seq("smt-z3", "smt-cvc5", "princess")

  private val ignoreCommon = Set(
    // Hangs
    "verification/invalid/ForallAssoc",
    "verification/invalid/i1295",
    // unknown/timeout VC but counter-example not found
    "verification/invalid/BadConcRope",
    // Lemmas used in one equation can leak in other equations due to https://github.com/epfl-lara/inox/issues/139
    "verification/invalid/Equations1",
    "verification/invalid/Equations2",
    "verification/invalid/Equations3",
  )

  private val ignoreZ3 = ignoreCommon ++
    Set(
      // Flaky
      "verification/valid/PackedFloat8",
      // The buggyAdd postcondition counterexample depends on z3's random seed:
      // replaying the same SMT session, half of the seeds find it in under a
      // minute and the others run into the 300 s timeout.
      "verification/invalid/RedBlackTree2",
    )

  private val ignoreCVC = ignoreCommon ++
    Set(
      // Unknown / cannot encode map with non-default values
      "verification/valid/ArraySlice",
      "verification/valid/BigIntMonoidLaws",
      "verification/valid/BigIntRing",
      "verification/valid/InnerClasses4",
      "verification/valid/Iterables",
      "verification/valid/PartialCompiler",
      "verification/valid/PartialKVTrace",
      // Times out on the symbolic signed bv2int range/sign reasoning
      "verification/valid/BitVectorBigIntConversions",
      "verification/valid/ADTWithArray4",
      "verification/valid/ADTWithArray6",
      "verification/valid/Array3",
      "verification/valid/Array4",
      // The transitivity of the equality of rationals is non-linear arithmetic
      "verification/valid/CustomEquality01",
    )

  private val ignorePrincess = ignoreCommon ++
    Set(
      // Times out: Princess heuristics get lost on the recursive law proof
      "verification/valid/ListMonoidLaws",
      "verification/valid/CustomEquality01", // Non-linear arithmetic (transitivity of the equality of rationals)
      "verification/valid/CustomEquality02", // Princess times out
      // Princess times out on the transitivity law of `EqualsLaws` in this suite, although it proves it in the same
      // configuration when the benchmark is verified alone from the command line
      "verification/valid/CustomEquality03",
      "verification/valid/CustomEquality04",
      "verification/valid/CustomEquality08",
      "verification/valid/CustomEquality09",
      "verification/valid/CustomEquality10",
      "verification/valid/CustomEquality11",
      "verification/valid/CustomEquality12",
      "verification/valid/CustomEquality13",
      "verification/valid/CustomEquality14",
      "verification/valid/EqualsOverrideCall",
      // Arrays
      "verification/valid/Exceptions4",
      // Strings
      "verification/valid/ExceptionMessages",
      "verification/valid/JavaExceptionMessages",
      // valid/MicroTests
      "verification/valid/ADTWithArray1",
      "verification/valid/ADTWithArray2",
      "verification/valid/ADTWithArray4",
      "verification/valid/ADTWithArray5",
      "verification/valid/ADTWithArray6",
      "verification/valid/Array1",
      "verification/valid/Array2",
      "verification/valid/Array3",
      "verification/valid/Array4",
      "verification/valid/ArrayUpdated",
      "verification/valid/Unsigned2",
      "verification/valid/Issue803",
      "verification/valid/Monads3",
      "verification/valid/Nested13",
      "verification/valid/SetIsEmpty",
      "verification/valid/Sets1",
      "verification/valid/Sets2",
      "verification/valid/Subtyping1",
      "verification/valid/FloatingPoints1",
      "verification/valid/FloatingPoints2",
      "verification/valid/FloatingPoints4",
      "verification/valid/FloatingPointFunctionProperties",
      "verification/valid/FloatingPointMinMax",

      // valid/
      "verification/valid/ArraySlice",
      "verification/valid/AnonymousClasses1",
      "verification/valid/AssociativeList",
      "verification/valid/AmortizedQueue",
      "verification/valid/BalancedParentheses",
      "verification/valid/BasicReal",
      "verification/valid/BinarySearch",
      "verification/valid/BinarySearchTreeQuant",
      "verification/valid/BinarySearchTreeQuant2",
      "verification/valid/BitsTricks",
      "verification/valid/BitsTricksSlow",
      "verification/valid/BooleanOps",
      "verification/valid/BVMaxInterpret",
      "verification/valid/CakeMixins",
      "verification/valid/CakeSelfTypes",
      "verification/valid/Composition",
      "verification/valid/ConcRope",
      "verification/valid/ConcTree",
      "verification/valid/ContMonad",
      "verification/valid/Count",
      "verification/valid/CovCollection",
      "verification/valid/Filter",
      "verification/valid/FiniteSort",
      "verification/valid/FlatMap",
      "verification/valid/FoolProofAdder",
      "verification/valid/FunctionMaps",
      "verification/valid/FunctionMapsObj",
      "verification/valid/GenericInstanceTests", // Princess times out
      "verification/valid/GenericOuters", // Princess times out
      "verification/valid/GenericOutersInherited", // Princess times out
      "verification/valid/GenericSortInvariants",
      "verification/valid/GodelNumbering",
      "verification/valid/Heaps",
      "verification/valid/HOInvocations2",
      "verification/valid/i1379a",
      "verification/valid/i1379e",
      "verification/valid/i1379f",
      "verification/valid/i1379g",
      "verification/valid/i1549",
      "verification/valid/IndependentHierarchies", // Princess times out
      "verification/valid/InnerClasses4",
      "verification/valid/InnerClassesInvariants",
      "verification/valid/InsertionSort",
      "verification/valid/IntSetInv",
      "verification/valid/Iterables",
      "verification/valid/LawTypeArgsElim",
      "verification/valid/LeanMergeSort",
      "verification/valid/ListMonad",
      "verification/valid/ListOperations",
      "verification/valid/LiteralMaps",
      "verification/valid/Longs",
      "verification/valid/MapDiff",
      "verification/valid/MapGetOrElse2",
      "verification/valid/MapGetPlus",
      "verification/valid/MemberClasses1", // Princess overflows its stack
      "verification/valid/MemberObjects", // Princess times out
      "verification/valid/MemberObjectsExtractors", // Princess times out
      "verification/valid/MemberObjectsParents", // Princess times out
      "verification/valid/MergeSort",
      "verification/valid/MergeSort2",
      "verification/valid/Monotonicity",
      "verification/valid/NNF",
      "verification/valid/PackedFloat8",
      "verification/valid/ParBalance",
      "verification/valid/PartialCompiler",
      "verification/valid/PartialKVTrace",
      "verification/valid/PositiveMap",
      "verification/valid/PropositionalLogic",
      "verification/valid/QuotientCollections", // Maps
      "verification/valid/QuotientConstructor", // Princess times out on an equality of two constructions
      "verification/valid/QuickSort",
      "verification/valid/QuickSortFilter",
      "verification/valid/RedBlackTree",
      "verification/valid/Reverse",
      "verification/valid/StableSorter",
      "verification/valid/TransitiveQuantification",
      "verification/valid/Trees1",
      "verification/valid/TupleInCovOption", // Princess times out
      "verification/valid/ValueClasses",
      "verification/valid/FloatProperties",
      "verification/valid/FloatEquiv",
      "verification/valid/FloatsToBits",

      // invalid/
      "verification/invalid/AbstractRefinementMap",
      "verification/invalid/Acc",
      "verification/invalid/AddNaturals1",
      "verification/invalid/AddNaturals2",
      "verification/invalid/ADTWithArray1",
      "verification/invalid/ADTWithArray2",
      "verification/invalid/Array1",
      "verification/invalid/Array2",
      "verification/invalid/Array3",
      "verification/invalid/Array4",
      "verification/invalid/Array5",
      "verification/invalid/Array6",
      "verification/invalid/Array7",
      "verification/invalid/Asserts1",
      "verification/invalid/AssociativityProperties",
      "verification/invalid/BadConcRope",
      "verification/invalid/BigArray",
      "verification/invalid/BinarySearch1",
      "verification/invalid/BinarySearch2",
      "verification/invalid/BinarySearch3",
      "verification/invalid/BraunTree",
      "verification/invalid/Choose1",
      "verification/invalid/Choose2",
      "verification/invalid/Existentials",
      "verification/invalid/ExternFallbackMut",
      "verification/invalid/FiniteSort",
      "verification/invalid/Float8",
      "verification/invalid/ForallAssoc",
      "verification/invalid/GenericOuters", // Princess overflows its stack
      "verification/invalid/GenericSortInvariants",
      "verification/invalid/Generics2",
      "verification/invalid/HiddenOverride",
      "verification/invalid/HOInvocations",
      "verification/invalid/i497",
      "verification/invalid/OpaqueExternClasses", // Princess returns unknown with opaque fields
      // Princess's counterexample does not pass --check-models
      "verification/invalid/i665",
      "verification/invalid/i1295",
      "verification/invalid/i1379c",
      "verification/invalid/i1506",
      "verification/invalid/InductTacticTest",
      "verification/invalid/InsertionSort",
      "verification/invalid/IntSet",
      "verification/invalid/IntSetUnit",
      "verification/invalid/InvisibleOpaque",
      "verification/invalid/Issue1167",
      "verification/invalid/Issue1167b",
      "verification/invalid/LawsExampleInvalid",
      "verification/invalid/ListOperations",
      "verification/invalid/Lists",
      "verification/invalid/MemberClassesMixing", // Princess overflows its stack
      "verification/invalid/MyTuple3",
      "verification/invalid/Nested15",
      "verification/invalid/Overrides",
      "verification/invalid/PackedFloat8",
      "verification/invalid/PartialSplit",
      "verification/invalid/PositiveMap",
      "verification/invalid/PositiveMap2",
      "verification/invalid/PropositionalLogic",
      "verification/invalid/RedBlackTree",
      "verification/invalid/RedBlackTree2",
      "verification/invalid/SimpleQuantification2",
      "verification/invalid/SpecWithExtern",
      "verification/invalid/FloatNonProperties",
      "verification/invalid/FloatNonAssociativity",
      "verification/invalid/FloatingPointFunctionsContradiction",
    )

  private val ignoreCodegen = Set(
    // assertion failed in `compileLambda`
    "verification/valid/GodelNumbering",
    // codegen for floating-point <-> ieee bit-representation conversions not implemented
    "verification/valid/FloatingPointFunctionProperties",
    "verification/valid/FloatsToBits",
    "verification/invalid/FloatingPointFunctionsContradiction",
  )

  private val ignoreCheckFiles = Map(
    // The test is correctly classified as invalid (at least 1 invalid VC),
    // but other VCs are sometimes classified as unknown and sometimes invalid
    Solver.cvc5 -> Set("verification/invalid/PreInPre")
  )

  override protected def optionsString(options: inox.Options): String = {
    "solver=" + options.findOptionOrDefault(inox.optSelectedSolvers).head + " " +
    "lucky=" + options.findOptionOrDefault(inox.solvers.unrolling.optFeelingLucky) + " " +
    "check=" + options.findOptionOrDefault(inox.solvers.optCheckModels) + " " +
    "codegen=" + options.findOptionOrDefault(evaluators.optCodeGen)
  }

  override def configurations: Seq[Seq[inox.OptionValue[?]]] = {
    // All configurations for all possible solvers and codegen / recursive evaluators
    // Note 1: For codegen, we only use Z3
    // Note 2: We opt in for early counter-example discovery for codegen with the "feeling lucky" option
    for {
      solver <- solvers
      codeGen <- Seq(false, true)
      if !codeGen || solver == "smt-z3"
      conf <- super.configurations.map {
        seq =>
          Seq(
            inox.optSelectedSolvers(Set(solver)),
            inox.solvers.optCheckModels(true),
            evaluators.optCodeGen(codeGen),
            inox.solvers.unrolling.optFeelingLucky(codeGen)) ++ seq
      }
    } yield conf
  }

  override def filter(ctx: inox.Context, name: String): FilterStatus = {
    val solvers = ctx.options.findOptionOrDefault(inox.optSelectedSolvers)
    assert(solvers.size == 1)
    val ignoredSolver = solvers.head match {
      case "smt-z3" => ignoreZ3(name)
      case "smt-cvc4" | "smt-cvc5" => ignoreCVC(name)
      case "princess" => ignorePrincess(name)
      case other => fail(s"An unknown solver: $other")
    }
    val ignoredCodegen = ctx.options.findOptionOrDefault(evaluators.optCodeGen) && ignoreCodegen(name)
    // the benchmarks that the budget of the suite tags with a tag that the build leaves out
    val skippedByTag = skippedByTags(name, Some(solvers.head))
    if (ignoredSolver || ignoredCodegen || skippedByTag) Ignore else super.filter(ctx, name)
  }

  import VerificationSuite._

  testPosAll("verification/valid", valid)

  testNegAllWithCheckFiles("verification/invalid", invalid, checkFileFilter = checkFileMapIgnore2Filter(ignoreCheckFiles))

  // Tests that should be rejected, but aren't
  testPosAll("verification/false-valid", falseValid)
}
object VerificationSuite {
  private lazy val valid = ComponentTestSuite.loadPrograms("verification/valid", recursive = true)
  private lazy val invalid = VerificationComponentTestSuite.loadProgramsWithCheckFiles("verification/invalid")
  private lazy val falseValid = ComponentTestSuite.loadPrograms("verification/false-valid")
}