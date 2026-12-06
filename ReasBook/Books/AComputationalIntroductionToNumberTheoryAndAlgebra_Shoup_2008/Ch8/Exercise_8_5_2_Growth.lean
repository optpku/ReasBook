/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_Walk
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_SignFamily

/-!
# `√n` growth of the expected distance of a symmetric walk

The expected distance `E[|Y₁ + ⋯ + Yₙ|]` of a sum of independent uniform signs, and the statement
that it is bounded above and below by positive constants times `√n`, with constants depending on
the fixed number of steps.
-/

open MeasureTheory

universe u

@[expose] public section

namespace Ch8

/-- The expected distance from the starting point after `n` steps: the Bochner integral of the
absolute position `E[|Y|] = ∫ ω, |walkSum Y n ω| ∂μ`. -/
noncomputable def expectedDistance {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ ω, |walkSum Y n ω| ∂μ

/-- The defining equation of `expectedDistance`. -/
theorem expectedDistance_apply {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    expectedDistance μ Y n = ∫ ω, |walkSum Y n ω| ∂μ := rfl

/-- The two-sided `√n` growth of the expected distance: there are positive constants `c₁` and `c₂`
with `c₁ * √n ≤ E[|Y|] ≤ c₂ * √n`. -/
def ExpectedDistanceGrowth {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    c₁ * Real.sqrt (n : ℝ) ≤ expectedDistance μ Y n ∧
    expectedDistance μ Y n ≤ c₂ * Real.sqrt (n : ℝ)

/-- Characterization of `ExpectedDistanceGrowth` by the explicit upper and lower `√n` bounds. -/
theorem expectedDistanceGrowth_iff {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    ExpectedDistanceGrowth μ Y n ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        c₁ * Real.sqrt (n : ℝ) ≤ ∫ ω, |walkSum Y n ω| ∂μ ∧
        (∫ ω, |walkSum Y n ω| ∂μ) ≤ c₂ * Real.sqrt (n : ℝ) := by
  simp only [ExpectedDistanceGrowth, expectedDistance_apply]

/-- Negating every step of a walk leaves the expected distance unchanged. -/
theorem expectedDistance_neg {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℝ) (n : ℕ) :
    expectedDistance μ (fun i ω ↦ -Y i ω) n = expectedDistance μ Y n := sorry

/-- The source claim for a general probability space: if `Y` is a mutually independent family of
uniform `{-1, 1}` signs and `n ≥ 1`, then the expected distance after `n` steps satisfies
`c₁ * √n ≤ E[|Y|] ≤ c₂ * √n` with fixed positive constants `c₁`, `c₂` independent of `n`. -/
theorem expectedDistanceGrowth_of_uniformSigns {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hY : IsUniformSignIidFamily μ Y n) :
    ExpectedDistanceGrowth μ Y n := sorry

/-- Explicit universal constants for the mean distance of the independent symmetric walk. -/
theorem expectedDistance_uniformSigns_bounds {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hY : IsUniformSignIidFamily μ Y n) :
    Real.sqrt n / Real.sqrt 3 ≤ expectedDistance μ Y n ∧
      expectedDistance μ Y n ≤ Real.sqrt n := by sorry

end Ch8

end
