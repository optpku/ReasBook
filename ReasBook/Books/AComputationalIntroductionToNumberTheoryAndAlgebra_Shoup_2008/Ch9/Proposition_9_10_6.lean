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

/-- The exact Mertens normalization estimate used by the source. -/
theorem rfn_mertens_reciprocal_bound :
    Asymptotics.IsBigO atTop (fun m : ℕ => (sourceGFactor m)⁻¹) (fun m : ℕ => (m.size : ℝ)) := by sorry

/-- An actual finite program inlines the given deterministic tester and emits the complete uniform factorization. -/
theorem rfn_actual_expected_runtime (tester : ANTLocal.IntRAM.Program) (τ : ℕ → ℝ)
    (htester : SourceDeterministicPrimalityTime tester τ) :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m),
      ANTLocal.RandomIntRAM.ExpectedWithin program [(m : ℤ)] (sourceFactoredResult m)
        (ENNReal.ofReal (K * (m.size : ℝ)^2 * τ m.size)) C d ∧
      ∀ fs : List ℕ, ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [(m : ℤ)] (fun out => out = fs.map Int.ofNat) = sourceRFNFinalLaw m fs := by sorry

end AntStatements.Ch9
