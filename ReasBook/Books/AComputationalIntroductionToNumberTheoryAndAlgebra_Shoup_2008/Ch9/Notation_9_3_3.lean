/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The notation draws a uniform RN value for the interval length and adds its lower endpoint. -/
def sourceIntervalDraw (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) : PMF ℤ := by
  letI : NeZero (m₂ - m₁ + 1).toNat := ⟨by omega⟩
  exact (PMF.uniformOfFintype (Fin (m₂ - m₁ + 1).toNat)).map
    (fun r => m₁ + (r.val : ℤ))

theorem interval_draw_uniform (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) (y : ℤ) :
    sourceIntervalDraw m₁ m₂ hm y =
      if m₁ ≤ y ∧ y ≤ m₂ then ((m₂ - m₁ + 1).toNat : ℝ≥0∞)⁻¹ else 0 := by sorry

end AntStatements.Ch9
