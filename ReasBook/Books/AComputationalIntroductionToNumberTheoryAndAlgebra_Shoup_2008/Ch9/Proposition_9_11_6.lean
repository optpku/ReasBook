/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourcePrimalityRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The supplied tester is an actual finite random program; its code is inlined and all time is charged. -/
theorem noisy_rfn_actual_expected_runtime
    (tester : ANTLocal.RandomIntRAM.Program) (test : SourcePrimalityTest) (τ : ℕ → ℝ)
    (htester : SourceProbabilisticPrimalityTime tester test τ) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m) (ε : ℝ),
      0 ≤ ε → sourceFalsePositiveBound test ε → ε * (Real.log m + 1) ≤ 1 / 2 →
      sourceRFNDelta m test ≤ 1 / 2 ∧
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)]
        (fun out => ∃ fs : List ℕ, out = fs.map Int.ofNat ∧
          1 ≤ fs.prod ∧ fs.prod ≤ m ∧ ∀ n ∈ fs, 2 ≤ n)
        (ENNReal.ofReal (K * (m.size : ℝ)^2 * τ m.size)) C d ∧
      ∀ fs : List ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] (fun out => out = fs.map Int.ofNat) =
          ((sourceNoisyRFNFinal m test).map Prod.fst) fs := by sorry

end AntStatements.Ch9
