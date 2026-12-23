/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint
import Mathlib.Tactic.Recall

noncomputable section

namespace TrustRegionSubproblem

variable {n : ℕ}

#check @_root_.TrustRegionSubproblem.cauchyPoint_eq_gradientBoundaryStep_of_nonpos_curvature

recall _root_.TrustRegionSubproblem.cauchyPoint_eq_of_nonpos_curvature (P : TrustRegionSubproblem n) (h_grad : P.gradient ≠ 0)
    (h_curv : P.gradientCurvature ≤ 0) :
    P.cauchyPoint = -(P.radius / ‖P.gradient‖) • P.gradient

recall _root_.TrustRegionSubproblem.gradient_ne_zero_of_pos_curvature (P : TrustRegionSubproblem n) (h_curv : 0 < P.gradientCurvature) :
    P.gradient ≠ 0

recall _root_.TrustRegionSubproblem.cauchyPoint_eq_scale_gradientBoundaryStep_of_pos_curvature (P : TrustRegionSubproblem n) (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPoint =
      min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 •
        P.gradientBoundaryStep

recall _root_.TrustRegionSubproblem.cauchyPoint_eq_of_pos_curvature (P : TrustRegionSubproblem n)
    (h_curv : 0 < P.gradientCurvature) :
    P.cauchyPoint =
      -(min ((‖P.gradient‖ ^ (3 : ℕ)) / (P.radius * P.gradientCurvature)) 1 *
          P.radius / ‖P.gradient‖) •
        P.gradient

end TrustRegionSubproblem
