/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Descent
import ReasLib.Analysis.Normed.CompactEstimates
import ReasLib.Analysis.InnerProductSpace.LeastSquaresVariation

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

namespace PowellYuanTrustRegionMethod

variable {m n : ℕ}

local notation "Pt" => EuclideanSpace ℝ (Fin n)
local notation "Ct" => EuclideanSpace ℝ (Fin m)
local notation "Jac" => Matrix (Fin n) (Fin m) ℝ
local notation "Hess" => Matrix (Fin n) (Fin n) ℝ
local notation "Run" => @ActualAlgorithmRun m n

namespace ActualAlgorithmRun

variable {r : @ActualAlgorithmRun m n} {h : r.satisfiesAssumption1362} {s : r.Source h}


private def jacobianMap : Jac ≃L[ℝ] (Ct →L[ℝ] Pt) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem jacobianMap_norm (A : Jac) : ‖jacobianMap A‖ = ‖A‖ :=
  (Matrix.l2_opNorm_def A).symm

private theorem normal_equations (A : Jac) (g : Pt) (v : Ct) :
    inner ℝ (jacobianMap A v)
      (g - jacobianMap A (A⁺.toEuclideanLin g)) = 0 := by
  have h : g - jacobianMap A (A⁺.toEuclideanLin g) =
      (P̄[A]).toEuclideanLin g := by
    change g - A.toEuclideanLin _ = _
    rw [← sub_powellYuanProjector_apply]
    abel
  rw [h]
  exact (Submodule.mem_orthogonal _ _).mp (tangent_mem_perp A g) _ ⟨v, rfl⟩

private theorem Source.inverse_estimate (s : r.Source h) :
    ∃ U : ℝ, 0 < U ∧ ∀ x ∈ h.omega,
      (∀ v, ‖v‖ ≤ U * ‖jacobianMap (r.constraintJacobianAt x) v‖) ∧
        ‖(r.constraintJacobianAt x)⁺‖ ≤ U := by
  let J := fun x => jacobianMap (r.constraintJacobianAt x)
  have hc : ContinuousOn J h.omega := jacobianMap.continuous.comp_continuousOn s.jacobian_cont
  have hi : ∀ x ∈ h.omega, Function.Injective (J x) := by
    intro x hx
    exact LinearMap.ker_eq_bot.mp (ker_toEuclideanLin_eq_bot_of_fullColumnRank _
      (h.jacobian_fullColumnRank x hx))
  obtain ⟨U, hU, hbound⟩ := (compact h).exists_uniform_left_bound hc hi
  refine ⟨U, hU, ?_⟩
  intro x hx
  refine ⟨hbound _ hx, ?_⟩
  rw [← jacobianMap_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ hU.le
  intro v
  have hfit := (LeastSquares.fitted_norm_le
    (normal_equations (r.constraintJacobianAt x) v)).1
  exact (hbound x hx _).trans (mul_le_mul_of_nonneg_left hfit hU.le)

private theorem Source.gradient_diff (s : r.Source h)
    {x y : Pt} (hx : x ∈ h.omega) (hy : y ∈ h.omega) :
    ‖r.gradientAt y - r.gradientAt x‖ =
      ‖fderiv ℝ s.objective y - fderiv ℝ s.objective x‖ := by
  rw [(hasGradientAt_iff_hasFDerivAt.mp (s.has_gradient x hx)).fderiv,
      (hasGradientAt_iff_hasFDerivAt.mp (s.has_gradient y hy)).fderiv,
      ← map_sub, LinearIsometryEquiv.norm_map]

private theorem Source.jacobian_diff (s : r.Source h)
    {x y : Pt} (hx : x ∈ h.omega) (hy : y ∈ h.omega) :
    ‖jacobianMap (r.constraintJacobianAt y) - jacobianMap (r.constraintJacobianAt x)‖ =
      ‖fderiv ℝ r.constraintResidualAt y - fderiv ℝ r.constraintResidualAt x‖ := by
  rw [(s.has_jacobian x hx).fderiv, (s.has_jacobian y hy).fderiv]
  change _ = ‖jacobianMap (r.constraintJacobianAt y).transpose -
    jacobianMap (r.constraintJacobianAt x).transpose‖
  rw [← map_sub, ← map_sub, jacobianMap_norm, jacobianMap_norm, ← Matrix.transpose_sub]
  simpa using (Matrix.l2_opNorm_conjTranspose
    (r.constraintJacobianAt y - r.constraintJacobianAt x)).symm

/-- On the compact convex set in Assumption 13.6.2 the estimates used for
the convergence proof follow from C² data and full column rank. In particular
no uniform bounds on the chosen pseudoinverses or multipliers are additional
inputs. -/
theorem Source.regular (s : r.Source h)
    (hf : ∀ x ∈ h.omega, ContDiffAt ℝ 2 s.objective x)
    (hc : ∀ x ∈ h.omega, ContDiffAt ℝ 2 r.constraintResidualAt x) :
    Nonempty (Regular s) := by
  obtain ⟨U, hU, hu⟩ := s.inverse_estimate
  obtain ⟨G, hG, hg⟩ := s.bounds
  obtain ⟨P, hP, hp⟩ := (compact h).exists_quadratic_first_order_bound h.omega_convex hf
  obtain ⟨Q, hQ, hq⟩ := (compact h).exists_quadratic_first_order_bound h.omega_convex hc
  let K := U * (P + 2 * U * G * Q)
  let L := max (max U K) (max P Q)
  have hUL : U ≤ L := le_max_of_le_left (le_max_left _ _)
  have hKL : K ≤ L := le_max_of_le_left (le_max_right _ _)
  have hPL : P ≤ L := le_max_of_le_right (le_max_left _ _)
  have hQL : Q ≤ L := le_max_of_le_right (le_max_right _ _)
  refine ⟨⟨L, hU.trans_le hUL, fun x hx => (hu x hx).2.trans hUL, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx y hy
    have hxy := LeastSquares.solution_change_le hU.le (hu x hx).1 (hu y hy).1
      (normal_equations _ (r.gradientAt x)) (normal_equations _ (r.gradientAt y))
    rw [s.gradient_diff hx hy, s.jacobian_diff hx hy] at hxy
    refine hxy.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hKL (norm_nonneg (y - x))))
    calc
      _ ≤ U * (P * ‖y - x‖ + 2 * U * G * (Q * ‖y - x‖)) := by
        apply mul_le_mul_of_nonneg_left _ hU.le
        apply add_le_add (hp x hx y hy).2.1
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hg x hx).1 (by positivity))
          (hq x hx y hy).2.1 (norm_nonneg _) (by positivity)
      _ = K * ‖y - x‖ := by unfold K; ring
  · intro x hx y hy
    exact (hq x hx y hy).1.trans (mul_le_mul_of_nonneg_right hQL (norm_nonneg _))
  · intro x hx v hv
    have hest := (hp x hx _ hv).2.2
    rw [add_sub_cancel_left, (hasGradientAt_iff_hasFDerivAt.mp (s.has_gradient x hx)).fderiv,
      Real.norm_eq_abs] at hest
    exact hest.trans (mul_le_mul_of_nonneg_right hPL (sq_nonneg _))
  · intro x hx v hv
    have hest := (hq x hx _ hv).2.2
    rw [add_sub_cancel_left, (s.has_jacobian x hx).fderiv, sub_sub] at hest
    exact hest.trans (mul_le_mul_of_nonneg_right hQL (sq_nonneg _))

/-- Twice continuously differentiable objective and constraints at each
point of the compact set, with ambient derivatives also at its boundary. -/
def Source.C2 (s : r.Source h) : Prop :=
  (∀ x ∈ h.omega, ContDiffAt ℝ 2 s.objective x) ∧
  (∀ x ∈ h.omega, ContDiffAt ℝ 2 r.constraintResidualAt x)

end ActualAlgorithmRun

end PowellYuanTrustRegionMethod

end
