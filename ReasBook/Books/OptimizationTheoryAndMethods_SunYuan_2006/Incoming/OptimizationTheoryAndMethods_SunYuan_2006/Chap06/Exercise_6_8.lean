/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint

#check (_root_.TrustRegionSubproblem.cauchyPoint_eq_gradientBoundaryStep_of_nonpos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.gradientCurvature ≤ 0 →
    P.cauchyPoint = P.gradientBoundaryStep)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_8.lean
Chapter06 Exercise 6.8 (1): if `g_k ≠ 0` and `g_kᵀ B_k g_k ≤ 0`, then the Cauchy point is
the boundary steepest-descent step `-(Δ_k / ‖g_k‖) • g_k`.
-/
#check (_root_.TrustRegionSubproblem.cauchyPoint_eq_of_nonpos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.gradient ≠ 0 → P.gradientCurvature ≤ 0 →
    P.cauchyPoint = -(P.radius / ‖P.gradient‖) • P.gradient)

#check (_root_.TrustRegionSubproblem.gradient_ne_zero_of_pos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), 0 < P.gradientCurvature → P.gradient ≠ 0)

#check (_root_.TrustRegionSubproblem.cauchyPoint_eq_scale_gradientBoundaryStep_of_pos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), 0 < P.gradientCurvature →
    P.cauchyPoint =
      min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 •
        P.gradientBoundaryStep)

/- Chapter06 Exercise 6.8 (2): if `0 < g_kᵀ B_k g_k`, hence automatically `g_k ≠ 0`, then the
Cauchy point is `-(min (‖g_k‖^3 / (Δ_k * g_kᵀ B_k g_k)) 1 * Δ_k / ‖g_k‖) • g_k`.
-/
#check (_root_.TrustRegionSubproblem.cauchyPoint_eq_of_pos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), 0 < P.gradientCurvature →
    P.cauchyPoint =
      -(min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 *
          P.radius / ‖P.gradient‖) •
        P.gradient)
