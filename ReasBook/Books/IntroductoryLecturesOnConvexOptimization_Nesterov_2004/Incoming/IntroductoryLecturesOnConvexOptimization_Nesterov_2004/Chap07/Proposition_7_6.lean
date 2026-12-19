/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.AsymptoticComplexity

noncomputable section

open Asymptotics
open Filter

local notation "DimPair" => ℕ × ℕ

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_6.lean -/
#check (AsymptoticComplexity.gradientComplexity_isBigO_interiorPoint :
    (δ : DimPair → ℝ) →
    (∀ᶠ dims in AsymptoticComplexity.restrictedDimensionFilter, 0 < δ dims) →
    (∀ᶠ dims in AsymptoticComplexity.restrictedDimensionFilter, δ dims ≤ (dims.1 : ℝ)) →
    ∃ C > 0,
      (∀ᶠ dims in AsymptoticComplexity.restrictedDimensionFilter,
          δ dims ≤ C / (dims.2 : ℝ)) →
        (fun dims : DimPair ↦
          (dims.1 : ℝ) ^ (2 : ℕ) * (dims.2 : ℝ) ^ (2 : ℕ) +
            (1 / (8 : ℝ)) * Real.rpow (dims.1 : ℝ) (5 / 2 : ℝ) *
              ((dims.2 : ℝ) + (dims.1 : ℝ)) * Real.log (dims.1 : ℝ)) =O[
                AsymptoticComplexity.restrictedDimensionFilter]
          (fun dims ↦
            (dims.2 : ℝ) * Real.rpow (dims.1 : ℝ) (5 / 2 : ℝ) *
              ((dims.2 : ℝ) + (dims.1 : ℝ)) * Real.log ((dims.1 : ℝ) / δ dims)))

end
