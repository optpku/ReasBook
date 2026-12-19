/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_2
import ReasLib.Optimization.Algorithms.TrustRegion.WeightedOptimality

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_10.lean
Exercise 6.10 of Sun and Yuan, Optimization Theory and Methods (2006).
A step minimizes the quadratic model over the ellipsoid precisely when it
admits a multiplier satisfying the five weighted trust-region KKT conditions.
-/
#check (_root_.GeneralizedTrustRegionSubproblem.isSolution_iff_exists_multiplier :
  ∀ {n : ℕ} (P : GeneralizedTrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)),
    P.IsSolution sStar ↔
      ∃ lambdaStar : ℝ,
        0 ≤ lambdaStar ∧
        (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
        P.weightedNorm sStar ≤ P.radius ∧
        lambdaStar * (P.radius - P.weightedNorm sStar) = 0 ∧
        (P.shiftedHessian lambdaStar).PosSemidef)
