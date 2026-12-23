/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_36
import ReasLib.Analysis.Matrix.SymmetricFrobenius
import Mathlib.Analysis.Calculus.ContDiff.Operations

open scoped RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_38/Support.lean
The Frobenius norm on `𝕊^n` induces the pseudometric used for continuous linear map calculus. -/
#check (@_root_.RealSymmetricMatrixSpace.symmetricMatrixPseudoMetricSpace :
  ∀ {n : ℕ}, PseudoMetricSpace (𝕊^n))

/- The uniformity of the Frobenius pseudometric gives the topology on `𝕊^n`. -/
#check (@_root_.RealSymmetricMatrixSpace.symmetricMatrixTopologicalSpace :
  ∀ {n : ℕ}, TopologicalSpace (𝕊^n))

section

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/- Every continuous linear map into `𝕊^n` with its Frobenius norm topology is globally `C²`. -/
#check (_root_.ContinuousLinearMap.contDiff :
  ∀ A : E →L[ℝ] 𝕊^n, ContDiff ℝ 2 (A : E → 𝕊^n))

end

section

variable (m : ℕ) (μ : {μ : ℝ // 0 < μ})

/- For a fixed positive `μ`, rescaling by its reciprocal is a continuous linear map on
`𝕊^m` with the Frobenius norm topology, so the rescaling function is globally `C²`. -/
#check (_root_.contDiff_const_smul ((μ : ℝ)⁻¹) :
  ContDiff ℝ 2 (fun X : 𝕊^m ↦ ((μ : ℝ)⁻¹) • X))

end
