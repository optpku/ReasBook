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

/-- Printed Exercise8.56. Prime-power output size admits the same key bound with almost strong universality. -/
theorem exists_small_key_almost_strongly_universal_family :
    ∃ C : ℝ, 0 < C ∧ ∀ (m ℓ : ℕ), 0 < m → 0 < ℓ →
      (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e) →
      ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (k : ℕ) (hk : 0 < k) (hash : Fin k → (Fin ℓ → ZMod m) → ZMod m),
        (∀ s u, m * (Finset.univ.filter (fun r => hash r s = u)).card = k) ∧
        (∀ s t, s ≠ t → ∀ u v,
          ((Finset.univ.filter (fun r => hash r s = u ∧ hash r t = v)).card : ℝ) / k ≤
            (1 + α) / (m : ℝ) ^ 2) ∧
        Real.log k ≤ C * (Real.log m + Real.log ℓ + Real.log (1 / α)) := by sorry

end AntStatements.Ch8
