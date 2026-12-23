/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.QuasiNewton.IterationBounds

/- In positive natural dimension `n`, the relative-scale iteration budget from (7.4.24) is
`R_n(δ) = (n / δ) log (1 + C / n)`, where
`C = L² R² / (δ (1 - 2δ) (f^*)²)`. The dimension-free comparison is
`R_∞(δ) = L² R² / (δ² (1 - 2δ) (f^*)²)`.
The mixed-accuracy budget uses the same scaled logarithm comparison. Proposition 7.39 uses
`R_n(δ)` as a sufficient lower bound on the iteration index for upper relative accuracy. -/

#check (_root_.QuasiNewton.relativeScaleIterationBound :
  (n : ℕ+) → (δ L R fStar : ℝ) → ℝ)

#check (_root_.QuasiNewton.relativeScaleIterationBound_def :
  ∀ (n : ℕ+) (δ L R fStar : ℝ),
    QuasiNewton.relativeScaleIterationBound n δ L R fStar =
      ((n : ℝ) / δ) *
        Real.log
          (1 +
            ((L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
              (δ * (1 - 2 * δ) * fStar ^ (2 : ℕ))) / (n : ℝ)))

#check (_root_.QuasiNewton.relativeScaleUniformBound :
  (δ L R fStar : ℝ) → ℝ)

#check (_root_.QuasiNewton.relativeScaleUniformBound_def :
  ∀ (δ L R fStar : ℝ),
    QuasiNewton.relativeScaleUniformBound δ L R fStar =
      (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
        (δ ^ (2 : ℕ) * (1 - 2 * δ) * fStar ^ (2 : ℕ)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_40.lean
Proposition 7.40. If `δ ∈ (0, 1 / 2)` and `L`, `R`, and `f^*` are positive, the
relative-scale iteration bound `R_n(δ)` from (7.4.24) is strictly less than the dimension-free
bound `R_∞(δ)`. The strict inequality follows from `log (1 + x) < x` at `x = C / n > 0`
and the identity `C / δ = R_∞(δ)`. -/
#check (_root_.QuasiNewton.relativeScaleIterationBound_lt_uniformBound :
  ∀ (n : ℕ+) (δ L R fStar : ℝ),
    δ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
    0 < L → 0 < R → 0 < fStar →
    QuasiNewton.relativeScaleIterationBound n δ L R fStar <
      QuasiNewton.relativeScaleUniformBound δ L R fStar)
