/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter Topology SunYuanProjection
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace
namespace AdaptivePenaltyNullSpaceMethod
variable {ambientDim constraintDim tangentDim : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "Method" => AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim

-- S-108-L131
recall _root_.AdaptivePenaltyNullSpaceMethod.liminf_stoppingResidual_eq_zero_of_eventually_constant_stageSigma (f : Point → ℝ) (S : Set Point) (method : Method)
    (h : method.ConvergenceData f S)
    (hdiv : Tendsto method.hessianApproximationReciprocalEnvelopePartialSum atTop atTop) :
    liminf (fun k : ℕ ↦ method.stoppingResidual (k + 1)) atTop = 0

-- S-108-L142
recall _root_.AdaptivePenaltyNullSpaceMethod.tendsto_stoppingResidual_zero_of_bounded_hessianApproximation (f : Point → ℝ) (S : Set Point) (method : Method)
    (h : method.ConvergenceData f S)
    (h_hessianApproximation_stages_bounded :
      Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1)))
    (h_beta0_pos : 0 < method.β₀) :
    Tendsto (fun k : ℕ ↦ method.stoppingResidual (k + 1)) atTop (nhds 0)

end AdaptivePenaltyNullSpaceMethod
end
