/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceLeftoverHash
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8

/-- Printed Exercise8.52. One constant controls the logarithmic key size across all parameters. -/
theorem exists_small_key_almost_universal_family :
    ∃ C : ℝ, 0 < C ∧ ∀ (m ℓ : ℕ), 0 < m → 0 < ℓ →
      ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (k : ℕ) (hk : 0 < k) (hash : Fin k → (Fin ℓ → ZMod m) → ZMod m),
        (∀ s t, s ≠ t →
          ((Finset.univ.filter (fun r => hash r s = hash r t)).card : ℝ) / k ≤ (1 + α) / m) ∧
        Real.log k ≤ C * (Real.log m + Real.log ℓ + Real.log (1 / α)) := by sorry

end AntStatements.Ch8
