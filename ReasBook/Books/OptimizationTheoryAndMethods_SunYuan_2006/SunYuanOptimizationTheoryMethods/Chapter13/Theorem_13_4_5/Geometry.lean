/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1
import SunYuanOptimizationTheoryMethods.Chapter13.Corollary_13_6_5.RealProjection
import ReasLib.Optimization.TrustRegion.PenaltyModel

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace SunYuanProjection

variable {m n t : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "U" => EuclideanSpace ℝ (Fin m)
local notation "W" => EuclideanSpace ℝ (Fin t)
local notation "Jac" => Matrix (Fin n) (Fin m) ℝ
local notation "BasisMat" => Matrix (Fin n) (Fin t) ℝ

theorem transpose_inner (A : Jac) (v : V) (w : U) :
    ⟪A.transpose.toEuclideanLin v, w⟫ = ⟪v, A.toEuclideanLin w⟫ := by
  have h : A.transpose.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A))
  rw [h, LinearMap.adjoint_inner_left]

theorem transpose_norm (A : Jac) : ‖A.transpose‖ = ‖A‖ := by
  simpa using A.l2_opNorm_conjTranspose

theorem gram_identity (Z : BasisMat) (h : Z.transpose * Z = 1) (v : W) :
    Z.transpose.toEuclideanLin (Z.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, h]
  ext i
  simp [Matrix.toEuclideanLin]

theorem norm_basis (Z : BasisMat) (h : Z.transpose * Z = 1) (v : W) :
    ‖Z.toEuclideanLin v‖ = ‖v‖ := by
  have h' := transpose_inner Z (Z.toEuclideanLin v) v
  rw [gram_identity Z h, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h'
  nlinarith [norm_nonneg (Z.toEuclideanLin v), norm_nonneg v]

theorem norm_transpose_le (Z : BasisMat) (h : Z.transpose * Z = 1) (v : V) :
    ‖Z.transpose.toEuclideanLin v‖ ≤ ‖v‖ := by
  let u := Z.transpose.toEuclideanLin v
  have h1 := (transpose_inner Z v u).trans_le
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  change ⟪u, u⟫ ≤ ‖v‖ * ‖Z.toEuclideanLin u‖ at h1
  rw [real_inner_self_eq_norm_sq, norm_basis Z h] at h1
  change ‖u‖ ≤ ‖v‖
  nlinarith [norm_nonneg v]

theorem annihilate (A : Jac) (Z : BasisMat) (h : IsNullSpaceBasisFor A Z) (w : U) :
    Z.transpose.toEuclideanLin (A.toEuclideanLin w) = 0 := by
  let u := Z.transpose.toEuclideanLin (A.toEuclideanLin w)
  have hk : A.transpose.toEuclideanLin (Z.toEuclideanLin u) = 0 :=
    congrArg (WithLp.toLp 2) (h.isReducedNullMatrix.mem_ker u.ofLp)
  have ho := transpose_inner A (Z.toEuclideanLin u) w
  rw [hk, inner_zero_left, real_inner_comm, ← transpose_inner] at ho
  exact inner_self_eq_zero.mp ho.symm

/-- The reduced norm equals the norm left after projecting onto the Jacobian range.
No identification of successive null-space bases is needed. -/
theorem projection_norm (A : Jac) (Z : BasisMat) (h : IsNullSpaceBasisFor A Z)
    (hz : Z.transpose * Z = 1) (v : V) :
    ‖v - A.toEuclideanLin ((A⁺).toEuclideanLin v)‖ = ‖Z.transpose.toEuclideanLin v‖ := by
  let w := (A⁺).toEuclideanLin v
  let y := v - A.toEuclideanLin w
  have hk : A.transpose.toEuclideanLin y = 0 := by
    apply orthogonalComplement_eq_zero_under_transpose
    change v - A.toEuclideanLin (Matrix.pseudoinverseMulVec A v) ∈ _
    rw [realToEuclideanLin_pseudoinverseMulVec]
    exact Submodule.sub_starProjection_mem_orthogonal (K := A.toEuclideanLin.range) v
  obtain ⟨u, hu⟩ := h.isReducedNullMatrix.eq_mulVec y.ofLp (congrArg WithLp.ofLp hk)
  have he : y = Z.toEuclideanLin (WithLp.toLp 2 u) :=
    congrArg (WithLp.toLp 2) hu.symm
  have ht : Z.transpose.toEuclideanLin y = Z.transpose.toEuclideanLin v := by
    rw [show y = v - A.toEuclideanLin w from rfl, map_sub, annihilate A Z h, sub_zero]
  change ‖y‖ = _
  rw [← ht, he, gram_identity Z hz, norm_basis Z hz]

/-- One-sided change of a reduced gradient under simultaneous changes of the
gradient and of the Jacobian, in the matrix operator norm. -/
theorem reduced_change (A B : Jac) (Z Y : BasisMat)
    (haz : IsNullSpaceBasisFor A Z) (hby : IsNullSpaceBasisFor B Y)
    (hz : Z.transpose * Z = 1) (hy : Y.transpose * Y = 1) (g f : V) :
    ‖Z.transpose.toEuclideanLin g‖ ≤ ‖Y.transpose.toEuclideanLin f‖ + ‖f - g‖ +
      ‖B.transpose - A.transpose‖ * (‖B⁺‖ * ‖f‖) := by
  let w := (B⁺).toEuclideanLin f
  have he : Z.transpose.toEuclideanLin (g - A.toEuclideanLin w) =
      Z.transpose.toEuclideanLin g := by rw [map_sub, annihilate A Z haz, sub_zero]
  have he' : g - A.toEuclideanLin w =
      (f - B.toEuclideanLin w) - (f - g) + (B - A).toEuclideanLin w := by
    rw [map_sub, LinearMap.sub_apply]
    abel
  have ht : ‖B.transpose - A.transpose‖ = ‖B - A‖ := by
    rw [← Matrix.transpose_sub, transpose_norm]
  rw [← he, ← projection_norm B Y hby hy, ht]
  refine (norm_transpose_le Z hz _).trans ?_
  rw [he']
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  exact ((B - A).l2_opNorm_mulVec w).trans
    (mul_le_mul_of_nonneg_left ((B⁺).l2_opNorm_mulVec f) (norm_nonneg _))

/-- Change of stopping residual across a single accepted trial segment. -/
theorem residual_change (A B : Jac) (Z Y : BasisMat)
    (haz : IsNullSpaceBasisFor A Z) (hby : IsNullSpaceBasisFor B Y)
    (hz : Z.transpose * Z = 1) (hy : Y.transpose * Y = 1)
    (g f : V) (c c' : U) {P K d : ℝ} (hp : 0 ≤ P) (hk : 0 ≤ K) (hd : 0 ≤ d)
    (hi : ‖B⁺‖ ≤ P) (hf : ‖f‖ ≤ K) (hg : ‖f - g‖ ≤ K * d)
    (hc : ‖c' - c‖ ≤ K * d) (ha : ‖B.transpose - A.transpose‖ ≤ K * d) :
    nullSpaceStoppingResidual c Z g ≤ nullSpaceStoppingResidual c' Y f +
      (2 * K + K * (P * K)) * d := by
  have hc' : ‖c‖ ≤ ‖c'‖ + K * d := by
    rw [norm_sub_rev] at hc
    linarith [norm_sub_norm_le c c']
  have hr := (reduced_change A B Z Y haz hby hz hy g f).trans
    (add_le_add (add_le_add le_rfl hg) (mul_le_mul ha
      (mul_le_mul hi hf (norm_nonneg _) hp) (by positivity) (by positivity)))
  unfold nullSpaceStoppingResidual EqualityConstrained.NullSpace.reducedGradient
  linarith

/-- The shifted reduced gradient from the tangent subproblem differs from Zᵀg
by at most M times the size of the normal step. -/
theorem shifted_reduced_bound (Z : BasisMat) (hz : Z.transpose * Z = 1)
    (g d : V) (B : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hb : ‖B‖ ≤ M) :
    ‖nullSpaceReducedGradient Z g‖ ≤
      ‖nullSpaceReducedGradient Z (g + B.toEuclideanLin d)‖ + M * ‖d‖ := by
  unfold nullSpaceReducedGradient
  have h := (norm_transpose_le Z hz (B.toEuclideanLin d)).trans
    ((B.l2_opNorm_mulVec d).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
  rw [map_add]
  exact (norm_le_norm_add_norm_sub
    (Z.transpose.toEuclideanLin g + Z.transpose.toEuclideanLin (B.toEuclideanLin d))
    (Z.transpose.toEuclideanLin g)).trans
    (add_le_add le_rfl (by simpa using h))

end SunYuanProjection
