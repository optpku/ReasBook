/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.SpectralRadiusObjective

open scoped BigOperators RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_18.lean
Definition 7.18 assigns to a family of real symmetric matrices in `𝕊^n` the objective
`x ↦ ρ(∑ᵢ xᵢ Aᵢ)`, with the spectral radius converted to `ℝ`. The coefficient sum
uses `Matrix.linearCombination`. -/
#check (_root_.Matrix.spectralRadiusObjective :
  ∀ {p n : ℕ}, (Fin p → 𝕊^n) → EuclideanSpace ℝ (Fin p) → ℝ)

#check (_root_.Matrix.spectralRadiusObjective_apply :
  ∀ {p n : ℕ} (coeffMatrices : Fin p → 𝕊^n) (x : EuclideanSpace ℝ (Fin p)),
    _root_.Matrix.spectralRadiusObjective coeffMatrices x =
      (spectralRadius ℝ
        (∑ i : Fin p, x i • (coeffMatrices i : Matrix (Fin n) (Fin n) ℝ))).toReal)
