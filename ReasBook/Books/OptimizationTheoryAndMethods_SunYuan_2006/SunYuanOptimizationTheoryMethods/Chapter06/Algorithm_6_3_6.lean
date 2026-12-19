/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.NthRoot.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_3_3
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_3_4
import ReasLib.Analysis.Calculus.Gradient.Hessian.MatrixWitness
import ReasLib.Optimization.Algorithms.TrustRegion.TensorTransition
import Mathlib.Tactic.Recall

noncomputable section

-- Domain-style sampling for Algorithm 6.3.6:
-- * Primary domain: tensor-interpolation trial models and quadratic trust-region trial models on
--   `ℝ^n`.
-- * Sampled project owners in that domain:
--   `tensorGramInverseCombination`, `quarticTensorGramInverseCombination`,
--   `TrustRegionSubproblem`, `TrustRegionSubproblem.feasibleSet`, `hessianAt`, and
--   `hessianMatrixAt`.
-- * Best owner abstractions:
--   the Step `4` interpolation tensors belong to the Chapter 6 interpolation owners
--   `tensorGramInverseCombination` and `quarticTensorGramInverseCombination`, while the Step `6`
--   quadratic model belongs to the Chapter 6 owner `TrustRegionSubproblem`; the Hessian link is
--   the Chapter 3 owner `hessianAt`, and its Euclidean matrix surface is the upstream bridge/view
--   `hessianMatrixAt`.
-- * Primitive data for the transition are therefore the selected interpolation sites, their
--   interpolation right-hand sides, the canonical quadratic trust-region subproblem, the
--   gradient at `xc`, the Step `6` Hessian-matrix owner `HasHessianMatrixAt f xc`, and the
--   recorded Step `5`/`6` trial outputs. The tensors `Tc` and `Vc` are derived API, not
--   primitive stored fields.

section

variable {n p : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Tensor3N" => ThirdOrderTensor n
local notation "Tensor4N" => _root_.Tensor4 n

#check @_root_.HasHessianMatrixAt

namespace HasHessianMatrixAt

#check @_root_.HasHessianMatrixAt.differentiableAt

recall _root_.HasHessianMatrixAt.eq_hessianMatrixAt {f : Point → ℝ} {x : Point} {H : MatrixN}
    (h : HasHessianMatrixAt f x H) :
    H = hessianMatrixAt f x

#check @_root_.HasHessianMatrixAt.toEuclideanCLM_eq_hessianAt

end HasHessianMatrixAt

#check @_root_.TensorMethodTransition

namespace TensorMethodTransition

recall _root_.TensorMethodTransition.gradient_eq_quadraticSubproblem_gradient (A : TensorMethodTransition n p) :
    gradient A.f A.xc = A.quadraticSubproblem.gradient

recall _root_.TensorMethodTransition.hasHessianMatrixAt (A : TensorMethodTransition n p) :
    HasHessianMatrixAt A.f A.xc A.quadraticSubproblem.hessianApprox

recall _root_.TensorMethodTransition.hessianApprox_eq_hessianMatrixAt (A : TensorMethodTransition n p) :
    A.quadraticSubproblem.hessianApprox = hessianMatrixAt A.f A.xc

recall _root_.TensorMethodTransition.hessianAt_eq_hessianApprox (A : TensorMethodTransition n p) :
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        A.quadraticSubproblem.hessianApprox) =
      hessianAt A.f A.xc

recall _root_.TensorMethodTransition.hasHessianAt (A : TensorMethodTransition n p) :
    HasFDerivAt (gradient A.f)
      (((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        A.quadraticSubproblem.hessianApprox))
      A.xc

#check @_root_.TensorMethodTransition.selectedPastPoint

#check @_root_.TensorMethodTransition.selectedPastPoint_eq

#check @_root_.TensorMethodTransition.injective_selectedPastIndex

#check @_root_.TensorMethodTransition.linearIndependent_selectedPastPoint

#check @_root_.TensorMethodTransition.Tc

#check @_root_.TensorMethodTransition.Vc

recall _root_.TensorMethodTransition.Tc_interpolates (A : TensorMethodTransition n p) :
    tensorLeastNormInterpolates A.selectedPastPoint A.tensorInterpolationData A.Tc

recall _root_.TensorMethodTransition.Tc_isMinOn_feasibleSet (A : TensorMethodTransition n p) :
    IsMinOn (fun T ↦ T.fullFrobeniusNorm)
      (tensorLeastNormFeasibleSet A.selectedPastPoint A.tensorInterpolationData) A.Tc

recall _root_.TensorMethodTransition.Vc_mem_feasibleSet (A : TensorMethodTransition n p) :
    A.Vc ∈ quarticTensorFeasibleSet A.selectedPastPoint A.quarticInterpolationData

recall _root_.TensorMethodTransition.Vc_isMinOn_feasibleSet (A : TensorMethodTransition n p) :
    IsMinOn (fun V ↦ V.frobeniusNorm)
      (quarticTensorFeasibleSet A.selectedPastPoint A.quarticInterpolationData) A.Vc

#check @_root_.TensorMethodTransition.quadraticStep_mem_feasibleSet

recall _root_.TensorMethodTransition.norm_dN_le_radius (A : TensorMethodTransition n p) :
    ‖A.dN‖ ≤ A.quadraticSubproblem.radius

#check @_root_.TensorMethodTransition.tensorTrialPoint

#check @_root_.TensorMethodTransition.quadraticTrialPoint

recall _root_.TensorMethodTransition.quadraticTrialPoint_mem_closedBall (A : TensorMethodTransition n p) :
    A.quadraticTrialPoint ∈ Metric.closedBall A.xc A.quadraticSubproblem.radius

#check @_root_.TensorMethodTransition.tensorPreferred

#check @_root_.TensorMethodTransition.xNext

#check @_root_.TensorMethodTransition.ΔNext

#check @_root_.TensorMethodTransition.fNext

#check @_root_.TensorMethodTransition.tensorPreferred_iff

#check @_root_.TensorMethodTransition.xNext_eq_choose

#check @_root_.TensorMethodTransition.ΔNext_eq_choose

#check @_root_.TensorMethodTransition.xNext_eq_tensorTrialPoint

#check @_root_.TensorMethodTransition.xNext_eq_quadraticTrialPoint

#check @_root_.TensorMethodTransition.ΔNext_eq_tensorRadius

#check @_root_.TensorMethodTransition.ΔNext_eq_quadraticRadius

#check @_root_.TensorMethodTransition.fNext_eq_value

end TensorMethodTransition

end
