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

/-- The acceptance and mean-trial bounds follow from prime density in the actual RP experiment. -/
theorem rp_acceptance_and_round_count (m : ℕ) (hm : 2 ≤ m) (test : SourcePrimalityTest) :
    sourcePrimeCounting m / ((m : ℝ) - 1) ≤
      (sourcePrimeTrial (Finset.Icc 2 m) (by sorry) test).toMeasure.real {o | o.2 = true} ∧
    (∫⁻ o, (o.1 : ℝ≥0∞) ∂(sourceRPLaw m hm test).toMeasure) ≤
      ((m - 1 : ℕ) : ℝ≥0∞) / sourcePrimeCounting m := by sorry

/-- A finite RAM program inlines the given actual tester; no free primality oracle or free cost field is used. -/
theorem rp_actual_expected_runtime
    (tester : ANTLocal.RandomIntRAM.Program) (test : SourcePrimalityTest) (τ : ℕ → ℝ)
    (htester : SourceProbabilisticPrimalityTime tester test τ) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) (hm : 2 ≤ m),
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)]
        (fun out => ∃ n : ℕ, 2 ≤ n ∧ n ≤ m ∧ out = [(n : ℤ)])
        (ENNReal.ofReal (K * (m.size : ℝ) * τ m.size)) C d ∧
      (∀ n : ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] (fun out => out = [(n : ℤ)]) = sourceRPOutput m hm test n) ∧
      (∫⁻ o, (o.1 : ℝ≥0∞) ∂(sourceRPLaw m hm test).toMeasure) ≤ K * m.size := by sorry

end AntStatements.Ch9
