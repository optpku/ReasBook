/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint

open scoped Matrix.Norms.L2Operator

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Lemma_6_1_3.lean

Chapter06 Lemma 6.1.3. If the step `s_k` solves the trust-region subproblem (6.1.1),
the predicted reduction `q^(k) 0 - q^(k) s_k` is bounded below by the standard
trust-region Cauchy decrease estimate. Here `q^(k)` is the quadratic model of `P`,
and `‖P.hessianApprox‖` is the Euclidean operator norm `‖B_k‖₂`. At zero operator
norm the estimate uses the full radius, so Lean's division-by-zero convention
does not weaken the textbook bound. The proof compares the exact minimizer
with a feasible step on the steepest-descent ray.
-/
#check (_root_.TrustRegionSubproblem.predictedReduction_ge_cauchyBound :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (sk : EuclideanSpace ℝ (Fin n)),
    P.IsSolution sk →
      P.predictedReduction sk ≥
        if ‖P.hessianApprox‖ = 0 then
          (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius
        else
          (1 / 2 : ℝ) * ‖P.gradient‖ *
            min P.radius (‖P.gradient‖ / ‖P.hessianApprox‖))
