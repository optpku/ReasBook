/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.UnitBallBoundaryExtension

open scoped WithTopConvexAnalysis

/- The unit-disk extension on the Euclidean plane is zero in the open unit disk,
agrees with the datum on the unit circle, and is infinite outside the closed disk. -/
#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension :
  (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ) →
    EuclideanSpace ℝ (Fin 2) → WithTop ℝ)

#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension_eq_zero_of_norm_lt_one :
  ∀ {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (_ : ‖x‖ < 1),
    _root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ x = 0)

#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension_eq_top_of_not_mem_closedBall :
  ∀ {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (_ : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    _root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ x = ⊤)

#check (_root_.WithTopConvexAnalysis.mem_dom_unitBallBoundaryExtension_iff :
  ∀ {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)},
    x ∈ dom (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ) ↔
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

#check (_root_.WithTopConvexAnalysis.zero_le_withTopRealPart_unitBallBoundaryExtension :
  ∀ {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (_ : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ φ z)
    {x : EuclideanSpace ℝ (Fin 2)}
    (_ : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    0 ≤ withTopRealPart (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ) x)

#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension_eq_zero_of_mem_closedBall :
  ∀ {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ}
    (_ : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ z = 0)
    {x : EuclideanSpace ℝ (Fin 2)}
    (_ : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
    _root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ x = 0)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_8.lean
For nonnegative boundary data, the finite real part is convex on its effective
domain, which is the closed unit disk. -/
#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension_convex_and_effectiveDomain :
  ∀ (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (_ : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ φ z),
    ConvexOn ℝ (dom (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ))
        (withTopRealPart (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ)) ∧
        dom (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ) =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/- The lower-semicontinuity clause of Proposition 3.8. For nonnegative boundary
data, lower semicontinuity holds exactly when the datum vanishes on the circle. -/
#check (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension_lowerSemicontinuous_iff_eq_zero :
  ∀ (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → ℝ)
    (_ : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ φ z),
    LowerSemicontinuous (_root_.WithTopConvexAnalysis.unitBallBoundaryExtension φ) ↔
      ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, φ z = 0)
