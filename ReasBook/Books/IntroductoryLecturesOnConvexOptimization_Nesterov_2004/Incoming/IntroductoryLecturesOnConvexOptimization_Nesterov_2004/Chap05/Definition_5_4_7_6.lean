/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_7
import ReasLib.Analysis.Convex.LpEpigraph

open scoped EuclideanSpaceLp

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_7_6.lean
Definition 5.4.7.6 gives the finite-dimensional `ℓ_p` epigraph cone in height-first order
`(τ, z)`, for `1 ≤ p < ∞`. The carrier pulls the constrained epigraph of the intrinsic
seminorm from Definition 3.7 back along `Prod.swap`, with the whole Euclidean space as
the feasible set. The coordinate view uses the inverse of `EuclideanSpace.equiv (Fin n) ℝ`
and bounds the `WithLp` norm of the coordinate function by the same height. -/
#check (_root_.lpNormEpigraphCone :
  ∀ (n : ℕ) (p : EuclideanSpace.LpExponent), Set (ℝ × EuclideanSpace ℝ (Fin n)))

#check (_root_.mem_lpNormEpigraphCone_iff :
  ∀ (n : ℕ) {p : EuclideanSpace.LpExponent} {τ : ℝ} {z : EuclideanSpace ℝ (Fin n)},
    (τ, z) ∈ lpNormEpigraphCone n p ↔ ‖z‖_[p] ≤ τ)

#check (_root_.mem_lpNormEpigraphCone_coord_iff :
  ∀ (n : ℕ) (p : EuclideanSpace.LpExponent) {τ : ℝ} {z : Fin n → ℝ},
    (τ, (EuclideanSpace.equiv (Fin n) ℝ).symm z) ∈ lpNormEpigraphCone n p ↔
      ‖WithLp.toLp (p : ENNReal) z‖ ≤ τ)
