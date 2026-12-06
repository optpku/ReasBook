/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch8
attribute [local instance] Classical.propDecidable

/-- Divisibility indicators in the actual uniform experiment on1,...,m. -/
def divisibilityIndicator (m i : ℕ) : Fin m → ℝ := fun a => if i ∣ a.val + 1 then 1 else 0

def distinctPrimeCount (m : ℕ) : Fin m → ℝ := fun a => (a.val + 1).primeFactors.card

/-- All five parts of printed Exercise8.32; the three constants are uniform in m. -/
theorem prime_factor_concentration :
    ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
      ∀ (m : ℕ) (hm : 3 ≤ m),
      letI : NeZero m := ⟨by omega⟩
      let μ := (PMF.uniformOfFintype (Fin m)).toMeasure
      let X := distinctPrimeCount m
      (∀ i : ℕ, 1 ≤ i → i ≤ m →
        1 / (i : ℝ) - 1 / m < (∫ a, divisibilityIndicator m i a ∂μ) ∧
        (∫ a, divisibilityIndicator m i a ∂μ) ≤ 1 / i) ∧
      (∀ a, X a = ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime,
        divisibilityIndicator m p a) ∧
      |(∫ a, X a ∂μ) - Real.log (Real.log m)| ≤ c₁ ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≤ m → q ≤ m → p ≠ q →
        (∫ a, divisibilityIndicator m p a * divisibilityIndicator m q a ∂μ) -
          (∫ a, divisibilityIndicator m p a ∂μ) * (∫ a, divisibilityIndicator m q a ∂μ) ≤
        (1 / (m : ℝ)) * (1 / (p : ℝ) + 1 / q)) ∧
      variance X μ ≤ Real.log (Real.log m) + c₂ ∧
      (∀ α : ℝ, 1 ≤ α →
        μ.real {a | α * Real.sqrt (Real.log (Real.log m)) ≤
          |X a - Real.log (Real.log m)|} ≤
        α⁻¹ ^ 2 * (1 + c₃ / Real.sqrt (Real.log (Real.log m)))) := by sorry

end AntStatements.Ch8
