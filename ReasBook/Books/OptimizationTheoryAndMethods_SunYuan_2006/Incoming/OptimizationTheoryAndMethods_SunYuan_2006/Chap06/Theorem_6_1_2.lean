/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.PosDef
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_3
import ReasLib.Optimization.Algorithms.TrustRegion.Optimality

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Theorem_6_1_2.lean
Theorem 6.1.2 of Sun and Yuan, Optimization Theory and Methods (2006).
A solution of the quadratic trust-region subproblem is a feasible global minimizer.
The optimality conditions use the shifted Hessian and state the radius constraint explicitly.
-/
#check (_root_.TrustRegionSubproblem.isSolution_iff_exists_multiplier :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (sStar : EuclideanSpace ℝ (Fin n)),
    P.IsSolution sStar ↔
      ∃ lambdaStar : ℝ,
        0 ≤ lambdaStar ∧
        (P.shiftedHessian lambdaStar).mulVec sStar.ofLp = -P.gradient.ofLp ∧
        ‖sStar‖ ≤ P.radius ∧
        lambdaStar * (P.radius - ‖sStar‖) = 0 ∧
        (P.shiftedHessian lambdaStar).PosSemidef)
