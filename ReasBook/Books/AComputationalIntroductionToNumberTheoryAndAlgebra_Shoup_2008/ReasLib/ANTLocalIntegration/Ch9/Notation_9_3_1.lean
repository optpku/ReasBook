/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Theorem_9_3_1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProbabilisticAlgorithm

/-- Number of integers in the closed interval. -/
def intervalWidth (m₁ m₂ : ℤ) : ℕ := (m₂ - m₁ + 1).toNat

theorem intervalWidth_pos (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) : 0 < intervalWidth m₁ m₂ := by
  unfold intervalWidth
  omega

/-- The output law for `y ← {m₁, …, m₂}` is RN's zero-based law translated by `m₁`. -/
def intervalUniform (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) : PMF ℤ :=
  letI : NeZero (intervalWidth m₁ m₂) := ⟨(intervalWidth_pos m₁ m₂ hm).ne'⟩
  (uniformDrawOnInterval (intervalWidth m₁ m₂)).map (fun i => m₁ + (i.val : ℤ))

theorem intervalUniform_support (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) :
    (intervalUniform m₁ m₂ hm).support = Set.Icc m₁ m₂ := by sorry

theorem intervalUniform_support_finite_nonempty (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) :
    (intervalUniform m₁ m₂ hm).support.Finite ∧
      (intervalUniform m₁ m₂ hm).support.Nonempty := by sorry

theorem intervalUniform_apply (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂) (y : ℤ) :
    intervalUniform m₁ m₂ hm y =
      if y ∈ Set.Icc m₁ m₂ then (intervalWidth m₁ m₂ : ℝ≥0∞)⁻¹ else 0 := by sorry

/-- Translating the actual first successful RN draw yields the closed-interval output law. -/
theorem intervalUniform_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m₁ m₂ : ℤ) (hm : m₁ ≤ m₂)
    (draw : ℕ → Ω → Fin (2 ^ AntStatements.Ch9.sourceRNWidth (intervalWidth m₁ m₂)))
    (hlaw : ∀ i, HasLaw (draw i)
      (PMF.uniformOfFintype (Fin (2 ^ AntStatements.Ch9.sourceRNWidth
        (intervalWidth m₁ m₂)))).toMeasure μ)
    (hind : iIndepFun draw μ) :
    HasLaw (fun ω => m₁ + (AntStatements.Ch9.sourceRNOutput (intervalWidth m₁ m₂) draw ω : ℤ))
      (intervalUniform m₁ m₂ hm).toMeasure μ := by sorry

end ProbabilisticAlgorithm
