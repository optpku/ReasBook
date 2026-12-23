/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.Algorithms.TrustRegion.Subproblem
import Mathlib.Tactic.Recall

noncomputable section

section

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Chapter 6 already treats `TrustRegionSubproblem` as the owner of the step-space quadratic
-- model, feasible set, and predicted reduction. This file keeps that owner shape and treats the
-- current iterate `x_k` only as bridge data for the translated trust region and actual reduction.

#check @_root_.TrustRegionSubproblem

#check @_root_.TrustRegionSubproblem.quadraticModel

/-- A trust-region subproblem coerces to its quadratic model. -/
instance : CoeFun (TrustRegionSubproblem n) (fun _ ↦ Point → ℝ) where
  coe P := P.quadraticModel

/-- Evaluating a trust-region subproblem as a function agrees with its quadratic model. -/
theorem TrustRegionSubproblem.coeFn_apply (P : TrustRegionSubproblem n) (s : Point) :
    P s = P.quadraticModel s := rfl

recall _root_.TrustRegionSubproblem.quadraticModel_eq (P : TrustRegionSubproblem n) (s : Point) :
    P.quadraticModel s =
      P.fAtCenter + dotProduct P.gradient s +
        (1 / 2 : ℝ) * dotProduct s (P.hessianApprox.mulVec s)

recall _root_.TrustRegionSubproblem.quadraticModel_zero (P : TrustRegionSubproblem n) :
    P.quadraticModel 0 = P.fAtCenter

#check @_root_.TrustRegionSubproblem.feasibleSet

recall _root_.TrustRegionSubproblem.mem_feasibleSet_iff (P : TrustRegionSubproblem n) (s : Point) :
    s ∈ P.feasibleSet ↔ ‖s‖ ≤ P.radius

#check @_root_.TrustRegionSubproblem.IsSolution

#check @_root_.TrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn

recall _root_.TrustRegionSubproblem.mem_closedBall_iff (P : TrustRegionSubproblem n)
    (center x : Point) :
    x ∈ Metric.closedBall center P.radius ↔ ‖x - center‖ ≤ P.radius

recall _root_.TrustRegionSubproblem.center_add_mem_closedBall_iff (P : TrustRegionSubproblem n) (center s : Point) :
    center + s ∈ Metric.closedBall center P.radius ↔ s ∈ P.feasibleSet

#check @_root_.TrustRegionSubproblem.actualReduction

#check @_root_.TrustRegionSubproblem.actualReduction_eq_sub

#check @_root_.TrustRegionSubproblem.predictedReduction

#check @_root_.TrustRegionSubproblem.predictedReduction_eq

#check @_root_.TrustRegionSubproblem.hessianOperatorNorm

recall _root_.TrustRegionSubproblem.hessianOperatorNorm_eq (P : TrustRegionSubproblem n) :
    P.hessianOperatorNorm = ‖P.hessianApprox‖

#check @_root_.TrustRegionSubproblem.reductionRatio

#check @_root_.TrustRegionSubproblem.reductionRatio_eq

end
