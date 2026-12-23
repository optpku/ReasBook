/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.SR1

variable {n : ℕ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_8_12.lean
Definition 1.8.12. The inverse Hessian approximation `Hₖ`, gradient difference `γₖ`,
and step `δₖ` determine the secant residual `r = δₖ - Hₖ γₖ`. The correction
matrix `ΔHₖ` is the standard-basis realization of the rank-one operator
`rankOne ℝ r r` scaled by the reciprocal of `inner ℝ r γₖ`. The formula is
total and agrees with the SR1 outer-product correction.
-/
#check (_root_.SR1.inverseCorrection :
  Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    Matrix (Fin n) (Fin n) ℝ)

#check (_root_.SR1.inverseCorrection_apply :
  ∀ {Hk : Matrix (Fin n) (Fin n) ℝ} {γk δk : EuclideanSpace ℝ (Fin n)},
    inner ℝ (δk - Hk.toEuclideanLin γk) γk ≠ 0 →
    (_root_.SR1.inverseCorrection Hk γk δk).toEuclideanLin γk = δk - Hk.toEuclideanLin γk)

/- When the denominator is nonzero, the correction sends `γₖ` to the residual.
Adding this image to `Hₖ γₖ` gives `δₖ`, the secant equation. -/
#check (_root_.SR1.add_inverseCorrection_secant :
  ∀ (Hk : Matrix (Fin n) (Fin n) ℝ) (γk δk : EuclideanSpace ℝ (Fin n)),
    inner ℝ (δk - Hk.toEuclideanLin γk) γk ≠ 0 →
    (Hk + _root_.SR1.inverseCorrection Hk γk δk).toEuclideanLin γk = δk)
