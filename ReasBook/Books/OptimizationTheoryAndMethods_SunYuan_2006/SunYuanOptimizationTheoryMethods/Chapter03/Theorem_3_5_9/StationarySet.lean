/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_5_6

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The stationary points of `f` that lie in the level set `L(x₀)`. -/
def negativeCurvatureStationaryPointsInLevelSet
    (D : Set E) (f : E → ℝ) (x₀ : E) : Set E :=
  {x | x ∈ negativeCurvatureLevelSet D f x₀ ∧ IsStationaryPoint f x}

/-- Membership in `negativeCurvatureStationaryPointsInLevelSet D f x₀` means lying in the level
set `L(x₀)` and being stationary for `f`. -/
@[simp] theorem mem_negativeCurvatureStationaryPointsInLevelSet
    {D : Set E} {f : E → ℝ} {x₀ x : E} :
    x ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀ ↔
      x ∈ negativeCurvatureLevelSet D f x₀ ∧ IsStationaryPoint f x :=
  Iff.rfl

/-- Every point in `negativeCurvatureStationaryPointsInLevelSet D f x₀` lies in the level set
`L(x₀)`. -/
theorem negativeCurvatureStationaryPointsInLevelSet_subset_levelSet
    (D : Set E) (f : E → ℝ) (x₀ : E) :
    negativeCurvatureStationaryPointsInLevelSet D f x₀ ⊆
      negativeCurvatureLevelSet D f x₀ := fun _ hx ↦ hx.1

/-- Every point in `negativeCurvatureStationaryPointsInLevelSet D f x₀` is stationary for `f`. -/
theorem IsStationaryPoint.of_mem_negativeCurvatureStationaryPointsInLevelSet
    {D : Set E} {f : E → ℝ} {x₀ x : E}
    (hx : x ∈ negativeCurvatureStationaryPointsInLevelSet D f x₀) :
    IsStationaryPoint f x :=
  hx.2

end
