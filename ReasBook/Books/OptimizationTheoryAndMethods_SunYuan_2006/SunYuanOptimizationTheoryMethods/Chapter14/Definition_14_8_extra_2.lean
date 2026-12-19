/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_2.Secant

noncomputable section

section

universe u v

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Helper for Chapter14 Definition 14.8-extra-2: the canonical owner `SemismoothAt F x` is
exactly local Lipschitz regularity at `x` together with existence, for every direction `h`, of
the source linearization limit `lim_{V ∈ ∂ F (x + t • h'), h' → h, t ↓ 0} V h'`. -/
theorem semismoothAt_iff_existsLinearizationLimit
    {F : X → Y} {x : X} :
    SemismoothAt F x ↔
      LocallyLipschitzAt F x ∧
        ∀ h : X, ∃ l : Y, hasSemismoothLinearizationLimit F x h l :=
  semismoothAt_iff

namespace SemismoothAt

/-- Chapter14 Definition 14.8-extra-2: under the nontrivial source filter
`semismoothSelectionFilter F x h`, semismoothness at `x` provides the directional witness `l`
for the source generalized-Jacobian limit
`lim_{V ∈ ∂ F (x + t • h'), h' → h, t ↓ 0} V h'`. -/
theorem existsCommonLimit
    {F : X → Y} {x h : X} [Filter.NeBot (semismoothSelectionFilter F x h)]
    (h_semismooth : SemismoothAt F x) :
    ∃ l : Y, hasSemismoothLinearizationLimit F x h l := by
  -- Unpack the semismooth owner in the requested direction `h`.
  simpa using h_semismooth.exists_linearization_limit h

end SemismoothAt

#print axioms SemismoothAt.existsCommonLimit

end
