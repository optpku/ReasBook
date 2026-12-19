/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_1
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Definition_6_1_extra_3.lean
Chapter06 Definition 6.1-extra-3. The Cauchy point minimizes the quadratic model over feasible
nonnegative multiples of the selected steepest-descent step. The linearized and quadratic
minimality clauses use IsMinOn.
-/
#check (_root_.TrustRegionSubproblem.cauchyPoint_isCauchyPointOnGradientRay :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n),
    P.cauchyPoint ∈ P.gradientRayFeasibleSet ∧
      IsMinOn P.quadraticModel P.gradientRayFeasibleSet P.cauchyPoint)

#check (_root_.TrustRegionSubproblem.gradientBoundaryStep_isLinearizedSolution :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.IsLinearizedSolution P.gradientBoundaryStep)

#check (_root_.TrustRegionSubproblem.cauchyPointScale_eq_one_of_nonpos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.gradientCurvature ≤ 0 → P.cauchyPointScale = 1)

#check (_root_.TrustRegionSubproblem.cauchyPointScale_eq_min_of_pos_curvature :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), 0 < P.gradientCurvature →
    P.cauchyPointScale = min (‖P.gradient‖ ^ (3 : ℕ) / (P.radius * P.gradientCurvature)) 1)

#check (_root_.TrustRegionSubproblem.cauchyPoint_eq :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n),
    P.cauchyPoint = P.cauchyPointScale • P.gradientBoundaryStep)

#check (_root_.TrustRegionSubproblem.cauchyPoint_eq_of_ne_zero :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n), P.gradient ≠ 0 →
    P.cauchyPoint = -(P.cauchyPointScale * P.radius / ‖P.gradient‖) • P.gradient)
