/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_6
import ReasLib.Analysis.Convex.SeminormSmooth.PathEnergy

open InnerProductSpace
open scoped Gradient

/- The chain quadratic form used in the Hessian identity for Nesterov's function `f_k`
is a sum of squared adjacent differences on the prefix `0, …, k` and the two squared
endpoints. It is nonnegative and bounded by four times the squared Euclidean norm.
The Euclidean norm specialization of the seminorm Hessian criterion turns these
bounds into membership in `𝓕[L, p]¹¹`, with `p` the Euclidean norm seminorm. -/
#check (@_root_.nesterovChainQuadraticForm :
  ∀ {n : ℕ}, Fin n → EuclideanSpace ℝ (Fin n) → ℝ)

#check (@_root_.nesterovChainQuadraticForm_nonneg :
  ∀ {n : ℕ} (k : Fin n) (h : EuclideanSpace ℝ (Fin n)),
    0 ≤ nesterovChainQuadraticForm k h)

#check (@_root_.nesterovChainQuadraticForm_le_four_mul_norm_sq :
  ∀ {n : ℕ} (k : Fin n) (h : EuclideanSpace ℝ (Fin n)),
    nesterovChainQuadraticForm k h ≤ 4 * ‖h‖ ^ 2)

#check (@_root_.ConvexC1SeminormSmooth.of_path_hessian :
  ∀ {n : ℕ} (L : NNReal) (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    ContDiff ℝ 2 f →
    (∀ x h : EuclideanSpace ℝ (Fin n),
      inner ℝ (hessian f x h) h = ((L : ℝ) / 4) * nesterovChainQuadraticForm k h) →
    ConvexC1SeminormSmooth (normSeminorm ℝ (EuclideanSpace ℝ (Fin n))) L f)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_2.lean
The explicit Hessian quadratic form implies whole-space convexity and an
`L`-Lipschitz gradient in the Euclidean norm. -/
#check (@_root_.convexOn_and_lipschitzWith_gradient_of_path_hessian :
  ∀ {n : ℕ} (L : NNReal) (k : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    ContDiff ℝ 2 f →
    (∀ x h : EuclideanSpace ℝ (Fin n),
      inner ℝ (hessian f x h) h = ((L : ℝ) / 4) * nesterovChainQuadraticForm k h) →
    ConvexOn ℝ Set.univ f ∧ LipschitzWith L (∇ f))
