/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_5

import ReasLib.Analysis.InnerProductSpace.EuclideanSpace

open scoped BigOperators EuclideanSpaceLp

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_7.lean
Definition 3.7. For each dimension and each admissible exponent `1 ≤ p < ∞`, the coordinate
`ℓ_p` seminorm pulls back the `WithLp` norm along the Euclidean coordinate linear equivalence.
It vanishes only at zero. Its value is written `‖x‖_[p]`, and
`(EuclideanSpace.lpSeminorm n p).closedBall x₀ r` is the closed `ℓ_p` ball of radius `r`
about `x₀`, consisting of vectors whose difference from `x₀` has seminorm at most `r`. -/
#check (_root_.EuclideanSpace.lpSeminorm :
  ∀ (n : ℕ) (p : EuclideanSpace.LpExponent), Seminorm ℝ (EuclideanSpace ℝ (Fin n)))

#check (_root_.EuclideanSpace.LpExponent : Type)
#check (_root_.EuclideanSpace.LpExponent.instFactOneLE :
  ∀ p : EuclideanSpace.LpExponent, Fact (1 ≤ (p : ENNReal)))
#check (_root_.EuclideanSpace.LpExponent.toReal : EuclideanSpace.LpExponent → ℝ)
#check (_root_.EuclideanSpace.LpExponent.toReal_pos :
  ∀ p : EuclideanSpace.LpExponent, 0 < p.toReal)
#check (_root_.EuclideanSpace.LpExponent.instOne : One EuclideanSpace.LpExponent)
#check (_root_.EuclideanSpace.LpExponent.one_toReal :
  (1 : EuclideanSpace.LpExponent).toReal = 1)
#check (_root_.EuclideanSpace.lpSeminorm_isNorm :
  ∀ {n : ℕ} (p : EuclideanSpace.LpExponent), Seminorm.IsNorm (EuclideanSpace.lpSeminorm n p))

/- The power-sum formula gives both the raw seminorm evaluation and its notation form. -/
#check (_root_.EuclideanSpace.lpNorm_eq_sum :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace.LpExponent),
    ‖x‖_[p] = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal : ℝ))

#check (_root_.EuclideanSpace.lpSeminorm_one_apply :
  ∀ {n : ℕ} (x : EuclideanSpace ℝ (Fin n)),
    ‖x‖_[(1 : EuclideanSpace.LpExponent)] = ∑ i, ‖x i‖)
#check (_root_.EuclideanSpace.lpSeminorm_one_eq_l1Seminorm :
  ∀ {n : ℕ}, EuclideanSpace.lpSeminorm n (1 : EuclideanSpace.LpExponent) =
    EuclideanSpace.l1Seminorm n)
