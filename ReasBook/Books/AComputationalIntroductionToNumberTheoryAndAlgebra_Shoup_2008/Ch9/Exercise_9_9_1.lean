/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomFactored
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The expected number of prime occurrences, with repetitions, is asymptotic to loglogm. -/
theorem rs_expected_prime_count_asymptotic :
    (∀ m : ℕ, 2 ≤ m → sourceRSExpectedPrimes m ≠ ⊤ ∧
      (sourceRSExpectedPrimes m).toReal =
        ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, ((p : ℝ) - 1)⁻¹) ∧
    Tendsto (fun m : ℕ => (sourceRSExpectedPrimes m).toReal / Real.log (Real.log m))
      atTop (nhds 1) := by sorry

end AntStatements.Ch9
