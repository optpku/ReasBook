/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_12
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap01.Text_1_0_13
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap17.Proposition_17_48
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Example_20_34
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_40
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap20.Proposition_20_22

open scoped lp

open ERealFunction
open Filter
open SetValuedOperator
open scoped InnerProductSpace Pointwise SetValuedOperator Topology

universe u

noncomputable section

namespace HilbertBasis

local notation "L2" => ℓ²(ℕ, ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every diagonal weight is a positive real number. -/
private theorem weight_pos (β : ℕ → NNRealˣ) (n : ℕ) : 0 < (β n : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Units.ne_zero (β n)))

/-- The inner product of two vectors is the sum of the products of their coordinates. -/
private theorem hasSum_repr_mul_repr (b : HilbertBasis ℕ ℝ H) (x y : H) :
    HasSum (fun n ↦ b.repr x n * b.repr y n) ⟪x, y⟫_ℝ := by
  have hfun : (fun n ↦ ⟪x, b n⟫_ℝ * ⟪b n, y⟫_ℝ) = fun n ↦ b.repr x n * b.repr y n := by
    funext n
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, real_inner_comm]
  rw [← hfun]
  exact b.hasSum_inner_mul_inner x y

/-- A weight that is at most `1` does not increase the absolute value of a coordinate. -/
private theorem norm_weight_mul_le (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : L2) (n : ℕ) :
    ‖(β n : ℝ) * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, Real.norm_of_nonneg (weight_pos β n).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast hβ_le_one n)

-- Proof sketch: use `0 ≤ β n ≤ 1` to bound `‖β n * x n‖` by `‖x n‖`, then compare with `x`.
/-- The diagonal coordinate multiplier is square-summable on `ℓ²`. -/
private theorem diagonalForward_mem_lp (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : L2) :
    Memℓp (fun n ↦ (β n : ℝ) * x n) 2 := by
  -- The termwise estimate `‖β n * x n‖ ≤ ‖x n‖` transfers square summability from `x`.
  exact (lp.memℓp x).mono' (norm_weight_mul_le β hβ_le_one x)

/-- The diagonal coordinate multiplier on `ℓ²`. -/
private def diagonalForward (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : L2) : L2 :=
  ⟨fun n ↦ (β n : ℝ) * x n, diagonalForward_mem_lp β hβ_le_one x⟩

/-- The diagonal coordinate multiplier preserves addition. -/
private theorem diagonalForward_map_add (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x y : L2) :
    diagonalForward β hβ_le_one (x + y) =
      diagonalForward β hβ_le_one x + diagonalForward β hβ_le_one y := by
  -- Compare the two `ℓ²` vectors coordinatewise; the diagonal multiplier is pointwise additive.
  ext n
  change (β n : ℝ) * (x n + y n) = ((fun n ↦ (β n : ℝ) * x n) + fun n ↦ (β n : ℝ) * y n) n
  simp [mul_add]

/-- The diagonal coordinate multiplier preserves scalar multiplication. -/
private theorem diagonalForward_map_smul (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (a : ℝ) (x : L2) :
    diagonalForward β hβ_le_one (a • x) = a • diagonalForward β hβ_le_one x := by
  -- Compare the two `ℓ²` vectors coordinatewise; scalar multiplication commutes with the weights.
  ext n
  simp [diagonalForward, Pi.smul_apply, mul_assoc, mul_left_comm]

/-- The diagonal coordinate multiplier as a linear map on `ℓ²`. -/
private def diagonalForwardLinearMap (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) : L2 →ₗ[ℝ] L2 where
  toFun := diagonalForward β hβ_le_one
  map_add' := diagonalForward_map_add β hβ_le_one
  map_smul' := diagonalForward_map_smul β hβ_le_one

/-- The diagonal coordinate multiplier has operator norm at most `1`. -/
private theorem norm_diagonalForward_le (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : L2) :
    ‖diagonalForward β hβ_le_one x‖ ≤ 1 * ‖x‖ := by
  -- The `ℓ²` norm is monotone in the absolute values of the coordinates.
  rw [one_mul]
  exact lp.norm_mono two_ne_zero (norm_weight_mul_le β hβ_le_one x)

/-- The diagonal coordinate multiplier as a continuous linear map on `ℓ²`. -/
private def diagonalForwardContinuousLinearMap (β : ℕ → NNRealˣ)
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) : L2 →L[ℝ] L2 :=
  (diagonalForwardLinearMap β hβ_le_one).mkContinuous 1
    (norm_diagonalForward_le β hβ_le_one)

section Forward

variable (b : HilbertBasis ℕ ℝ H) (β : ℕ → NNRealˣ)
variable (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1)

/-- Example 20.41. The diagonal operator `B`, written as a bounded linear operator in
Hilbert-basis coordinates. -/
def diagonalForwardOperator : H →L[ℝ] H :=
  let e : H ≃L[ℝ] L2 := b.repr.toContinuousLinearEquiv
  e.symm.toContinuousLinearMap.comp
    ((diagonalForwardContinuousLinearMap β hβ_le_one).comp e.toContinuousLinearMap)

/-- Helper for Example 20.41: the forward diagonal operator acts on `b.repr` by
coordinatewise multiplication with the weights `β`. -/
@[simp] theorem repr_diagonalForwardOperator_apply
    (x : H) (n : ℕ) :
    b.repr (diagonalForwardOperator b β hβ_le_one x) n =
      (β n : ℝ) * b.repr x n := by
  -- Unfold the transported operator and evaluate the diagonal multiplier in `ℓ²` coordinates.
  simp [diagonalForwardOperator, diagonalForwardContinuousLinearMap, diagonalForwardLinearMap,
    diagonalForward, ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_symm_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply]

-- Proof sketch: in Hilbert-basis coordinates, `b n` is the `n`th unit vector, so the diagonal
-- multiplier scales that coordinate by `β n` and leaves all others zero.
/-- The weighted diagonal operator sends the basis vector `b n` to `β n • b n`. -/
theorem diagonalForwardOperator_apply_basis (n : ℕ) :
    diagonalForwardOperator b β hβ_le_one (b n) = (β n : ℝ) • b n := by
  -- Compare the two vectors in Hilbert-basis coordinates and isolate the unique nonzero slot.
  apply b.repr.injective
  ext m
  by_cases hm : m = n
  · subst hm
    rw [repr_diagonalForwardOperator_apply]
    simp [HilbertBasis.repr_apply_apply]
  · rw [repr_diagonalForwardOperator_apply]
    have horth : ⟪b m, b n⟫_ℝ = 0 := b.orthonormal.inner_eq_zero hm
    simp [HilbertBasis.repr_apply_apply, horth]

-- Proof sketch: transport `diagonalForwardOperator` to the diagonal multiplier on `ℓ²`, whose
-- matrix in the standard basis has real diagonal entries `β n`; such a diagonal operator equals
-- its adjoint, and conjugation by the Hilbert-basis equivalence preserves self-adjointness.
/-- The diagonal operator `B` is self-adjoint. -/
theorem diagonalForwardOperator_isSelfAdjoint [CompleteSpace H] :
    IsSelfAdjoint (diagonalForwardOperator b β hβ_le_one) := by
  -- Expand both inner products in Hilbert-basis coordinates and commute the real diagonal weights.
  refine LinearMap.IsSymmetric.isSelfAdjoint ?_
  intro x y
  calc
    ⟪diagonalForwardOperator b β hβ_le_one x, y⟫_ℝ
        = ∑' n, (b.repr (diagonalForwardOperator b β hβ_le_one x) n) * (b.repr y n) := by
            simpa [HilbertBasis.repr_apply_apply, real_inner_comm] using
              (b.tsum_inner_mul_inner (diagonalForwardOperator b β hβ_le_one x) y).symm
    _ = ∑' n, ((β n : ℝ) * b.repr x n) * (b.repr y n) := by
          refine tsum_congr fun n ↦ ?_
          rw [repr_diagonalForwardOperator_apply]
    _ = ∑' n, (b.repr x n) * ((β n : ℝ) * b.repr y n) := by
          refine tsum_congr fun n ↦ ?_
          ring
    _ = ∑' n, (b.repr x n) * (b.repr (diagonalForwardOperator b β hβ_le_one y) n) := by
          refine tsum_congr fun n ↦ ?_
          rw [repr_diagonalForwardOperator_apply]
    _ = ⟪x, diagonalForwardOperator b β hβ_le_one y⟫_ℝ := by
          simpa [HilbertBasis.repr_apply_apply, real_inner_comm] using
            b.tsum_inner_mul_inner x (diagonalForwardOperator b β hβ_le_one y)

-- Proof sketch: in Hilbert-basis coordinates, `diagonalForwardOperator` is multiplication by the
-- nonnegative diagonal sequence `β`; hence `⟪B x, x⟫ = ∑ β n * ‖x n‖^2 ≥ 0`.
/-- The diagonal operator `B` is monotone. -/
theorem diagonalForwardOperator_isMonotone :
    (diagonalForwardOperator b β hβ_le_one).toSetValuedOperator.IsMonotone := by
  refine (LinearMap.toSetValuedOperator_isMonotone_iff
    (diagonalForwardOperator b β hβ_le_one).toLinearMap).2 fun x ↦ ?_
  -- In coordinates, `⟪B x, x⟫` is the sum of the nonnegative terms `β n * (x n) ^ 2`.
  refine (hasSum_repr_mul_repr b (diagonalForwardOperator b β hβ_le_one x) x).nonneg fun n ↦ ?_
  rw [repr_diagonalForwardOperator_apply, mul_assoc]
  exact mul_nonneg (weight_pos β n).le (mul_self_nonneg _)

-- Proof sketch: Example 20.34 applies to bounded linear operators. Once `B` is identified as a
-- monotone bounded linear map, its associated singleton-valued set-valued operator is maximally
-- monotone.
/-- The diagonal operator `B` is maximally monotone as a singleton-valued set-valued operator. -/
theorem diagonalForwardOperator_isMaximallyMonotone :
    Maximal IsMonotone
      (diagonalForwardOperator b β hβ_le_one).toSetValuedOperator := by
  -- Once monotonicity is available, Example 20.34 upgrades the bounded linear
  -- map directly to maximal monotonicity.
  have hmonoLinear :
      (diagonalForwardOperator b β hβ_le_one).toLinearMap.IsMonotone :=
    (LinearMap.toSetValuedOperator_isMonotone_iff
      (diagonalForwardOperator b β hβ_le_one).toLinearMap).1
      (diagonalForwardOperator_isMonotone b β hβ_le_one)
  exact
    ContinuousLinearMap.toSetValuedOperator_isMaximallyMonotone_of_isMonotone
      (diagonalForwardOperator b β hβ_le_one) hmonoLinear

end Forward

section Inverse

variable (b : HilbertBasis ℕ ℝ H) (β : ℕ → NNRealˣ)

/-- The inverse diagonal coordinate condition holds at `0`. -/
private theorem diagonalInverseDomain_zero_mem :
    Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr (0 : H) n) 2 := by
  -- The Hilbert-basis coordinates of `0` vanish, so the inverse-weighted sequence is zero.
  convert (zero_memℓp : Memℓp (0 : ℕ → ℝ) 2) using 1
  ext n
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero]

/-- The inverse diagonal coordinate condition is closed under addition. -/
private theorem diagonalInverseDomain_add_mem {x y : H}
    (hx : Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr x n) 2)
    (hy : Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr y n) 2) :
    Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr (x + y) n) 2 := by
  -- Rewrite the weighted coordinates of `x + y` as the pointwise sum and use `Memℓp.add`.
  have hsum :
      Memℓp (fun n ↦ (β n : ℝ)⁻¹ * (b.repr x n + b.repr y n)) 2 := by
    have hfun :
        (fun n ↦ (β n : ℝ)⁻¹ * b.repr x n) + (fun n ↦ (β n : ℝ)⁻¹ * b.repr y n) =
          fun n ↦ (β n : ℝ)⁻¹ * (b.repr x n + b.repr y n) :=
      funext fun n ↦ (mul_add _ _ _).symm
    rw [← hfun]
    exact hx.add hy
  simpa [map_add] using hsum

/-- The inverse diagonal coordinate condition is closed under scalar multiplication. -/
private theorem diagonalInverseDomain_smul_mem (a : ℝ) {x : H}
    (hx : Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr x n) 2) :
    Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr (a • x) n) 2 := by
  -- Pull the scalar outside the weighted coordinates and reuse closure of `Memℓp` under scaling.
  simpa [map_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
    hx.const_mul a

/-- The dense proper linear subspace that forms the domain of the inverse diagonal operator. -/
def diagonalInverseDomain : Submodule ℝ H where
  carrier := {x | Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr x n) 2}
  zero_mem' := diagonalInverseDomain_zero_mem b β
  add_mem' := fun {_} {_} hx hy ↦ diagonalInverseDomain_add_mem b β hx hy
  smul_mem' := fun a {_} hx ↦ diagonalInverseDomain_smul_mem b β a hx

/-- Membership in the inverse diagonal domain means square summability of the inverse-weighted
coordinate sequence. -/
@[simp] theorem mem_diagonalInverseDomain (x : H) :
    x ∈ diagonalInverseDomain b β ↔ Memℓp (fun n ↦ (β n : ℝ)⁻¹ * b.repr x n) 2 :=
    Iff.rfl

/-- The inverse-weighted coordinate sequence attached to a domain element. -/
private def diagonalInverseCoordinates (x : diagonalInverseDomain b β) : L2 :=
  ⟨fun n ↦ (β n : ℝ)⁻¹ * b.repr x.1 n, x.2⟩

/-- Helper for Example 20.41: inverse-weighted coordinates are additive on the inverse domain. -/
private theorem diagonalInverseCoordinates_add
    (x y : diagonalInverseDomain b β) :
    diagonalInverseCoordinates b β (x + y) =
      diagonalInverseCoordinates b β x + diagonalInverseCoordinates b β y := by
  -- Compare the two `ℓ²` vectors coordinatewise after expanding `repr (x + y)`.
  ext n
  change (β n : ℝ)⁻¹ * b.repr ((x : H) + (y : H)) n =
      (β n : ℝ)⁻¹ * b.repr (x : H) n + (β n : ℝ)⁻¹ * b.repr (y : H) n
  rw [map_add, lp.coeFn_add, Pi.add_apply, mul_add]

/-- The inverse diagonal coordinate map preserves addition. -/
private theorem diagonalInverseLinearMap_map_add
    (x y : diagonalInverseDomain b β) :
    b.repr.symm (diagonalInverseCoordinates b β (x + y)) =
      b.repr.symm (diagonalInverseCoordinates b β x) +
        b.repr.symm (diagonalInverseCoordinates b β y) := by
  -- First normalize the inverse-weighted coordinates, then use linearity of `repr.symm`.
  rw [diagonalInverseCoordinates_add]
  exact map_add _ _ _

/-- The inverse diagonal coordinate map preserves scalar multiplication. -/
private theorem diagonalInverseLinearMap_map_smul
    (a : ℝ) (x : diagonalInverseDomain b β) :
    b.repr.symm (diagonalInverseCoordinates b β (a • x)) =
      a • b.repr.symm (diagonalInverseCoordinates b β x) := by
  -- Apply `repr` and compare the resulting `ℓ²` coordinates termwise.
  apply b.repr.injective
  ext n
  simp [diagonalInverseCoordinates, map_smul, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm]

/-- The linear map `A` on its dense proper domain. -/
def diagonalInverseLinearMap : diagonalInverseDomain b β →ₗ[ℝ] H where
  toFun := fun x ↦ b.repr.symm (diagonalInverseCoordinates b β x)
  map_add' := diagonalInverseLinearMap_map_add b β
  map_smul' := diagonalInverseLinearMap_map_smul b β

/-- The source-facing inverse operator `A = B⁻¹`. -/
def diagonalInverseOperator (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) : SetValuedOperator H H :=
  ((diagonalForwardOperator b β hβ_le_one).toSetValuedOperator)⁻¹

/-- Helper for Example 20.41: the inverse diagonal map acts on `b.repr` by
coordinatewise multiplication with the inverse weights `β⁻¹`. -/
@[simp] theorem repr_diagonalInverseLinearMap_apply
    (x : diagonalInverseDomain b β) (n : ℕ) :
    b.repr (diagonalInverseLinearMap b β x) n =
      (β n : ℝ)⁻¹ * b.repr (x : H) n := by
  -- Unfold the inverse coordinate model and read off the `n`th coordinate after applying `repr`.
  simp [diagonalInverseLinearMap, diagonalInverseCoordinates]

/-- Helper for Example 20.41: every image point `B x` satisfies the inverse weighted
coordinate condition defining `dom A`. -/
private theorem diagonalForwardOperator_mem_inverseDomain
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : H) :
    diagonalForwardOperator b β hβ_le_one x ∈ diagonalInverseDomain b β := by
  -- Rewrite the inverse-weighted coordinates of `B x` back to the original `ℓ²` coordinates.
  rw [mem_diagonalInverseDomain]
  have hcoords :
      (fun n ↦ (β n : ℝ)⁻¹ * b.repr (diagonalForwardOperator b β hβ_le_one x) n) = b.repr x := by
    funext n
    rw [repr_diagonalForwardOperator_apply]
    have hβn0_nnreal : (β n : NNReal) ≠ 0 := Units.ne_zero (β n)
    have hβn0 : (β n : ℝ) ≠ 0 := by
      exact_mod_cast hβn0_nnreal
    rw [← mul_assoc, inv_mul_cancel₀ hβn0, one_mul]
  have hxrepr : Memℓp (fun n ↦ (b.repr x : L2) n) 2 := (b.repr x).2
  simpa [hcoords] using hxrepr

-- Proof sketch: in Hilbert-basis coordinates, `B` maps `x` to the sequence `β n * x n`, so its
-- range consists exactly of those vectors whose inverse-weighted coordinates remain square
-- summable. That is precisely the defining condition for `diagonalInverseDomain`.
/-- Every value of the diagonal operator `B` lies in the domain of its inverse `A`. -/
theorem diagonalForwardOperator_mem_diagonalInverseDomain
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : H) :
    diagonalForwardOperator b β hβ_le_one x ∈ diagonalInverseDomain b β := by
  -- Use the direct coordinate computation instead of routing through the range theorem.
  exact diagonalForwardOperator_mem_inverseDomain b β hβ_le_one x

-- Proof sketch: in coordinates, `A` multiplies by `β n⁻¹` on the range of `B`, so applying `A`
-- after `B` cancels the diagonal weights coordinatewise.
/-- On the range of `B`, the inverse diagonal operator `A` satisfies `A (B x) = x`. -/
theorem diagonalInverseLinearMap_apply_diagonalForwardOperator
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : H) :
    diagonalInverseLinearMap b β
      ⟨diagonalForwardOperator b β hβ_le_one x,
        diagonalForwardOperator_mem_diagonalInverseDomain b β hβ_le_one x⟩ = x := by
  -- Compare the two vectors in Hilbert-basis coordinates and cancel `β n` pointwise.
  apply b.repr.injective
  ext n
  rw [repr_diagonalInverseLinearMap_apply, repr_diagonalForwardOperator_apply]
  have hβn0_nnreal : (β n : NNReal) ≠ 0 := Units.ne_zero (β n)
  have hβn0 : (β n : ℝ) ≠ 0 := by
    exact_mod_cast hβn0_nnreal
  rw [← mul_assoc, inv_mul_cancel₀ hβn0, one_mul]

-- Proof sketch: if `x` already lies in `diagonalInverseDomain`, then its coordinates are
-- inverse-weighted square summable. Applying `A` multiplies by `β n⁻¹`, and applying `B` then
-- multiplies by `β n`, so the two maps cancel on the domain.
/-- On its natural domain, the inverse diagonal operator `A` satisfies `B (A x) = x`. -/
theorem diagonalForwardOperator_apply_diagonalInverseLinearMap
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) (x : diagonalInverseDomain b β) :
    diagonalForwardOperator b β hβ_le_one (diagonalInverseLinearMap b β x) = x := by
  -- Compare the two vectors in Hilbert-basis coordinates and cancel `β n` pointwise.
  apply b.repr.injective
  ext n
  rw [repr_diagonalForwardOperator_apply, repr_diagonalInverseLinearMap_apply]
  have hβn0_nnreal : (β n : NNReal) ≠ 0 := Units.ne_zero (β n)
  have hβn0 : (β n : ℝ) ≠ 0 := by
    exact_mod_cast hβn0_nnreal
  rw [← mul_assoc, mul_inv_cancel₀ hβn0, one_mul]

-- Proof sketch: in Hilbert-basis coordinates, `B` maps `x` to the sequence `β n * x n`, so its
-- range consists exactly of those vectors whose inverse-weighted coordinates remain square
-- summable. That is precisely the defining condition for `diagonalInverseDomain`.
/-- The coordinate domain of the inverse diagonal operator is exactly the range of `B`. -/
theorem diagonalInverseDomain_eq_range_diagonalForwardOperator
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) :
    diagonalInverseDomain b β = (diagonalForwardOperator b β hβ_le_one).toLinearMap.range := by
  -- Use the two cancellation identities to identify the inverse domain with the range of `B`.
  ext x
  constructor
  · intro hx
    refine ⟨diagonalInverseLinearMap b β ⟨x, hx⟩, ?_⟩
    simpa using diagonalForwardOperator_apply_diagonalInverseLinearMap b β hβ_le_one ⟨x, hx⟩
  · rintro ⟨y, rfl⟩
    exact diagonalForwardOperator_mem_inverseDomain b β hβ_le_one y

-- Proof sketch: the previous range and inverse laws identify the singleton-valued operator
-- induced by `A` with the graph-inverse of the singleton-valued operator induced by `B`.
/-- The source-facing inverse operator agrees with the coordinate presentation on its natural
domain. -/
theorem diagonalInverseOperator_eq_ofFunction
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) :
    diagonalInverseOperator b β hβ_le_one =
      ofFunction (diagonalInverseDomain b β : Set H) (diagonalInverseLinearMap b β) := by
  -- Compare the two set-valued operators pointwise by translating inverse-graph membership.
  ext x y
  constructor
  · intro hy
    rw [diagonalInverseOperator, SetValuedOperator.mem_inverse_iff] at hy
    have hy' : x = diagonalForwardOperator b β hβ_le_one y := by
      simpa [ContinuousLinearMap.toSetValuedOperator] using hy
    have hx : x ∈ diagonalInverseDomain b β := by
      simpa [hy'] using diagonalForwardOperator_mem_inverseDomain b β hβ_le_one y
    refine ⟨hx, ?_⟩
    have hsub :
        (⟨x, hx⟩ : diagonalInverseDomain b β) =
          ⟨diagonalForwardOperator b β hβ_le_one y,
            diagonalForwardOperator_mem_inverseDomain b β hβ_le_one y⟩ := by
      exact Subtype.ext hy'
    simpa [hsub] using
      (diagonalInverseLinearMap_apply_diagonalForwardOperator b β hβ_le_one y).symm
  · rintro ⟨hx, rfl⟩
    rw [diagonalInverseOperator, SetValuedOperator.mem_inverse_iff]
    simpa [ContinuousLinearMap.toSetValuedOperator] using
      (diagonalForwardOperator_apply_diagonalInverseLinearMap b β hβ_le_one ⟨x, hx⟩).symm

/-- The inverse operator `A = B⁻¹` satisfies `dom A = ran B`. -/
theorem diagonalInverseOperator_dom_eq_range_diagonalForwardOperator
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) :
    (diagonalInverseOperator b β hβ_le_one).dom =
      (diagonalForwardOperator b β hβ_le_one).toLinearMap.range := by
  -- This is the canonical `dom_inverse = range` owner specialized to the forward diagonal map.
  rw [diagonalInverseOperator, SetValuedOperator.dom_inverse,
    ContinuousLinearMap.toSetValuedOperator_range]

/-- The inverse diagonal operator is at most single-valued. -/
theorem diagonalInverseOperator_isAtMostSingleValued
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) :
    IsAtMostSingleValued (diagonalInverseOperator b β hβ_le_one) := by
  -- Identify `A` with the singleton-valued operator attached to the inverse linear map.
  rw [diagonalInverseOperator_eq_ofFunction b β hβ_le_one]
  exact SetValuedOperator.isAtMostSingleValued_ofFunction
    (diagonalInverseDomain b β : Set H) (diagonalInverseLinearMap b β)

-- Proof sketch: the previous bridge theorem identifies the inverse diagonal operator with `B⁻¹`;
-- Proposition 20.22 then transports maximal monotonicity from the maximally monotone operator
-- induced by `B`.
/-- The inverse diagonal operator is maximally monotone under the weighted Hilbert-basis
hypotheses. -/
theorem diagonalInverseOperator_isMaximallyMonotone (b : HilbertBasis ℕ ℝ H)
    (β : ℕ → NNRealˣ) (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1) :
    Maximal IsMonotone (diagonalInverseOperator b β hβ_le_one) := by
  -- Proposition 20.22 transports maximal monotonicity across graph inversion.
  simpa [diagonalInverseOperator] using
    (SetValuedOperator.Maximal.inverse
      (diagonalForwardOperator_isMaximallyMonotone b β hβ_le_one))

section

variable [CompleteSpace H]

-- Proof sketch: in Hilbert-basis coordinates, `b n` is the `n`th unit vector, so the
-- inverse-weighted sequence is supported only at `n`.
/-- Helper for Example 20.41: every basis vector belongs to the inverse diagonal domain. -/
theorem basis_mem_diagonalInverseDomain (n : ℕ) :
    b n ∈ diagonalInverseDomain b β := by
  -- Rewrite the inverse-weighted coordinates of `b n` as the single supported sequence.
  rw [mem_diagonalInverseDomain]
  have hsingle :
      (fun m ↦ (β m : ℝ)⁻¹ * b.repr (b n) m) =
        fun m ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((β n : ℝ)⁻¹) : L2) m := by
    funext m
    by_cases hm : m = n
    · subst hm
      simp [HilbertBasis.repr_self]
    · simp [HilbertBasis.repr_self, hm]
  simpa [hsingle] using
    (show Memℓp
        (fun m ↦ (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((β n : ℝ)⁻¹) : L2) m) 2 from
      (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n ((β n : ℝ)⁻¹)).2)

-- Proof sketch: once `b n` is known to lie in the domain, applying the inverse diagonal map
-- multiplies the unique nonzero basis coordinate by `(β n)⁻¹`.
/-- Helper for Example 20.41: the inverse diagonal map sends `b n` to `(β n)⁻¹ • b n`. -/
theorem diagonalInverseLinearMap_apply_basis (n : ℕ) :
    diagonalInverseLinearMap b β ⟨b n, basis_mem_diagonalInverseDomain b β n⟩ =
      (β n : ℝ)⁻¹ • b n := by
  -- Compare both sides in Hilbert-basis coordinates, where only the `n`th coordinate survives.
  apply b.repr.injective
  ext m
  rw [repr_diagonalInverseLinearMap_apply, map_smul, HilbertBasis.repr_self]
  by_cases hm : m = n
  · subst hm
    simp
  · simp [lp.single_apply, hm]

-- Proof sketch: for `β n > 0`, the inverse-weighted coordinates of `β n • b n` are zero except
-- at the `n`th slot, where the value is `1`; this is the standard basis vector of `ℓ²`.
/-- Each weighted basis vector `β n • b n` belongs to the inverse diagonal domain. -/
theorem smul_basis_mem_diagonalInverseDomain (n : ℕ) :
    (β n : ℝ) • b n ∈ diagonalInverseDomain b β := by
  -- The inverse diagonal domain is a submodule, so it is closed under scalar multiplication.
  exact (diagonalInverseDomain b β).smul_mem (β n : ℝ)
    (basis_mem_diagonalInverseDomain b β n)

-- Proof sketch: the vectors `β n • b n` all lie in the domain and span the same linear span as
-- the basis vectors `b n`, since each `β n` is nonzero. The closed span of the Hilbert basis is
-- all of `H`, so the domain is dense.
/-- The inverse diagonal domain is dense when all weights are strictly positive. -/
theorem diagonalInverseDomain_dense :
    Dense (diagonalInverseDomain b β : Set H) := by
  -- Once the basis vectors lie in the domain, the dense span of the Hilbert basis sits inside it.
  have hspan :
      Submodule.span ℝ (Set.range b) ≤ diagonalInverseDomain b β := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact basis_mem_diagonalInverseDomain b β n
  have hdenseSpan : Dense ((Submodule.span ℝ (Set.range b) : Set H)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    simpa using b.dense_span
  exact Dense.mono (show ((Submodule.span ℝ (Set.range b) : Submodule ℝ H) : Set H) ⊆
      diagonalInverseDomain b β from hspan) hdenseSpan

-- Proof sketch: in Hilbert-basis coordinates, both inner products expand as the same series
-- `∑ (β n : ℝ)⁻¹ * x n * y n`, so the inverse diagonal map is symmetric on its domain.
/-- In Hilbert-basis coordinates, the inverse diagonal map is symmetric on its natural domain. -/
theorem diagonalInverseLinearMap_isSymmetric
    (x y : diagonalInverseDomain b β) :
    ⟪(x : H), diagonalInverseLinearMap b β y⟫_ℝ =
      ⟪diagonalInverseLinearMap b β x, (y : H)⟫_ℝ := by
  -- Both sides are the sum of the same coordinate series.
  have hfun : (fun n ↦ b.repr (x : H) n * b.repr (diagonalInverseLinearMap b β y) n) =
      fun n ↦ b.repr (diagonalInverseLinearMap b β x) n * b.repr (y : H) n := by
    funext n
    rw [repr_diagonalInverseLinearMap_apply, repr_diagonalInverseLinearMap_apply]
    ring
  have hleft := hasSum_repr_mul_repr b (x : H) (diagonalInverseLinearMap b β y)
  rw [hfun] at hleft
  exact hleft.unique (hasSum_repr_mul_repr b (diagonalInverseLinearMap b β x) (y : H))

-- Proof sketch: if the inverse diagonal domain were all of `H`, then `A` would be a symmetric
-- linear map defined everywhere, hence bounded by the Hellinger--Toeplitz theorem. So
-- `‖A (b n)‖ = (β n)⁻¹` would stay bounded, which contradicts `β n → 0`.
/-- The inverse diagonal domain is proper when the positive weights decrease to `0`. -/
theorem diagonalInverseDomain_ne_univ
    (hβ_tendsto : Tendsto (fun n ↦ (β n : ℝ)) atTop (𝓝 0)) :
    (diagonalInverseDomain b β : Set H) ≠ Set.univ := by
  intro hfull
  have hmem : ∀ x : H, x ∈ diagonalInverseDomain b β := fun x ↦ by
    rw [← SetLike.mem_coe, hfull]
    exact Set.mem_univ x
  -- View `A` as an everywhere-defined linear map; it is symmetric, hence continuous.
  let T : H →ₗ[ℝ] H := (diagonalInverseLinearMap b β).comp (LinearMap.id.codRestrict _ hmem)
  have hT : T.IsSymmetric := fun x y ↦
    (diagonalInverseLinearMap_isSymmetric b β ⟨x, hmem x⟩ ⟨y, hmem y⟩).symm
  let T' : H →L[ℝ] H := ⟨T, hT.continuous⟩
  -- Boundedness on the basis vectors gives `1 ≤ ‖A‖ * β n` for every `n`.
  have hone : ∀ n, 1 ≤ ‖T'‖ * (β n : ℝ) := fun n ↦ by
    have hn : T' (b n) = (β n : ℝ)⁻¹ • b n := diagonalInverseLinearMap_apply_basis b β n
    have hbound := T'.le_opNorm (b n)
    rw [hn, norm_smul, b.orthonormal.norm_eq_one, mul_one, mul_one,
      Real.norm_of_nonneg (inv_nonneg.2 (weight_pos β n).le)] at hbound
    exact (inv_le_iff_one_le_mul₀ (weight_pos β n)).1 hbound
  -- The right-hand side tends to `0`, a contradiction.
  have hlim : Tendsto (fun n ↦ ‖T'‖ * (β n : ℝ)) atTop (𝓝 0) := by
    simpa using hβ_tendsto.const_mul ‖T'‖
  exact absurd (ge_of_tendsto' hlim hone) (by norm_num)

-- Proof sketch: a dense linear subspace with nonempty interior is all of `H`; since the domain is
-- dense and proper, its interior must be empty.
/-- A dense proper linear subspace of the Hilbert space has empty interior, applied to the inverse
diagonal domain. -/
theorem diagonalInverseDomain_interior_eq_empty
    (hdense : Dense (diagonalInverseDomain b β : Set H))
    (hproper : (diagonalInverseDomain b β : Set H) ≠ Set.univ) :
    interior (diagonalInverseDomain b β : Set H) = ∅ := by
  -- A submodule with nonempty interior is the whole space, contradicting properness.
  by_contra hinterior
  have hnonempty : (interior (diagonalInverseDomain b β : Set H)).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hinterior
  have htop : diagonalInverseDomain b β = ⊤ :=
    Submodule.eq_top_of_nonempty_interior' _ hnonempty
  have hfull : (diagonalInverseDomain b β : Set H) = Set.univ := by
    simpa using congrArg (fun S : Submodule ℝ H ↦ (S : Set H)) htop
  exact hproper hfull

-- Proof sketch: in coordinates, `diagonalInverseLinearMap` multiplies by the positive sequence
-- `(β n : ℝ)⁻¹`, so the pointwise monotonicity inequality is a sum of nonnegative terms.
/-- The inverse diagonal map is monotone on its natural domain. -/
theorem diagonalInverseLinearMap_isMonotone :
    (ofFunction (diagonalInverseDomain b β : Set H)
      (diagonalInverseLinearMap b β)).IsMonotone := by
  rw [ofFunction_isMonotone_iff]
  intro x y
  -- With `z = x - y`, the pairing `⟪z, A z⟫` is the sum of the terms `(β n)⁻¹ * (z n) ^ 2`.
  rw [← map_sub, ← Submodule.coe_sub]
  refine (hasSum_repr_mul_repr b _ _).nonneg fun n ↦ ?_
  rw [repr_diagonalInverseLinearMap_apply, mul_left_comm]
  exact mul_nonneg (inv_nonneg.2 (weight_pos β n).le) (mul_self_nonneg _)

-- Proof sketch: Proposition 20.40 (2) applies directly to the primitive data
-- `diagonalInverseDomain b β` and `diagonalInverseLinearMap b β`; the only input is that the
-- inverse diagonal map is symmetric and monotone, which uses positivity of `(β n : ℝ)⁻¹` but not
-- the forward-operator bound `β n ≤ 1`.
/-- Helper for Example 20.41: affine real functions, viewed in `EReal`, belong to `Γ(ℝ)`. -/
private theorem realAffineMemGamma (c : ℝ) :
    (fun t : ℝ ↦ ((t - c : ℝ) : EReal)) ∈ gamma ℝ := by
  -- The scalar affine model is exactly Jensen linearity plus continuity.
  rw [mem_gamma_iff]
  refine ⟨?_, ?_⟩
  · refine IsConvex.of_forall ?_
    intro x y a ha0 ha1
    change (((a * x + (1 - a) * y - c : ℝ) : ℝ) : EReal) ≤
      (a : EReal) * ((x - c : ℝ) : EReal) + (1 - a : EReal) * ((y - c : ℝ) : EReal)
    exact le_of_eq <| by
      have hreal : a * x + (1 - a) * y - c = a * (x - c) + (1 - a) * (y - c) := by
        ring
      exact_mod_cast hreal
  · exact (continuous_coe_real_ereal.comp (continuous_id.sub continuous_const)).lowerSemicontinuous

/-- Helper for Example 20.41: each affine branch of the inverse supremal potential belongs to
`Γ(H)`. -/
private theorem diagonalInversePotentialBranch_memGamma
    (y : diagonalInverseDomain b β) :
    (fun x : H ↦
      (((⟪x, diagonalInverseLinearMap b β y⟫_ℝ -
          (1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ : ℝ) : EReal))) ∈ gamma H := by
  -- Compose the scalar affine model with the continuous linear functional `x ↦ ⟪x, A y⟫`.
  have hcomp :=
    mem_gamma_comp_continuousLinearMap
      (fun t : ℝ ↦
        ((t - ((1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ) : ℝ) : EReal))
      (innerSL ℝ (diagonalInverseLinearMap b β y))
      (realAffineMemGamma
        ((1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ))
  have hfun :
      ((fun t : ℝ ↦
          ((t - ((1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ) : ℝ) : EReal)) ∘
        innerSL ℝ (diagonalInverseLinearMap b β y)) =
      fun x : H ↦
        (((⟪x, diagonalInverseLinearMap b β y⟫_ℝ -
            (1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ : ℝ) : EReal)) := by
    ext x
    simp [Function.comp, innerSL_apply_apply, real_inner_comm]
  rw [← hfun]
  exact hcomp

omit [CompleteSpace H] in
/-- Helper for Example 20.41: the potential is the supremum of its affine branches. -/
private theorem diagonalInversePotential_apply (x : H) :
    (supremalPotential
        (diagonalInverseDomain b β) (diagonalInverseLinearMap b β) x : EReal) =
      ⨆ y : diagonalInverseDomain b β,
        (((⟪x, diagonalInverseLinearMap b β y⟫_ℝ -
          (1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ : ℝ) : EReal)) :=
  rfl

/-- The canonical potential attached to the inverse diagonal operator belongs to `Γ₀(H)`. -/
theorem diagonalInversePotential_mem_gammaZero :
    supremalPotential
        (diagonalInverseDomain b β) (diagonalInverseLinearMap b β) ∈ Γ₀(H) := by
  let F : H → EReal := fun x ↦ ⨆ y : diagonalInverseDomain b β,
    (((⟪x, diagonalInverseLinearMap b β y⟫_ℝ -
      (1 / 2 : ℝ) * ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ : ℝ) : EReal))
  -- Proposition 9.3: the supremum of the affine branches lies in `Γ(H)`.
  have hgamma : F ∈ gamma H :=
    iSup_mem_gamma _ fun y ↦ diagonalInversePotentialBranch_memGamma b β y
  have hproper : IsProper F := by
    refine ⟨fun x ↦ ne_of_gt
      (supremalPotential (diagonalInverseDomain b β) (diagonalInverseLinearMap b β) x).2, 0, ?_⟩
    -- At `0` every branch equals `-(1 / 2) * ⟪y, A y⟫`, which is at most `0`.
    refine (mem_dom_iff F 0).2 (lt_of_le_of_lt (iSup_le fun y ↦ ?_) EReal.zero_lt_top)
    have hy : 0 ≤ ⟪(y : H), diagonalInverseLinearMap b β y⟫_ℝ := by
      simpa using ofFunction_isMonotone_iff.1 (diagonalInverseLinearMap_isMonotone b β) y 0
    rw [inner_zero_left, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith
  exact properIoi_mem_gammaZero_of_mem_gamma hproper hgamma

-- Proof sketch: apply Proposition 20.40 (3) to the subspace `diagonalInverseDomain b β` and the
-- symmetric linear map `diagonalInverseLinearMap b β`; the needed maximal monotonicity of `A`
-- comes from `diagonalInverseOperator_isMaximallyMonotone`, which identifies its graph with the
-- subdifferential of the associated supremal potential.
/-- The subdifferential of the canonical potential is exactly the inverse diagonal operator. -/
theorem subdifferential_diagonalInversePotential_eq
    (hβ_le_one : ∀ n, (β n : NNReal) ≤ 1)
    :
    ∂ (supremalPotential
      (diagonalInverseDomain b β) (diagonalInverseLinearMap b β)) =
        diagonalInverseOperator b β hβ_le_one := by
  -- First use Proposition 20.40 in the canonical `ofFunction` form, then rewrite back to `A`.
  have hmax :
      Maximal IsMonotone
        (ofFunction (diagonalInverseDomain b β : Set H) (diagonalInverseLinearMap b β)) := by
    simpa [diagonalInverseOperator_eq_ofFunction b β hβ_le_one] using
      (diagonalInverseOperator_isMaximallyMonotone b β hβ_le_one)
  rw [diagonalInverseOperator_eq_ofFunction b β hβ_le_one]
  exact SetValuedOperator.subdifferential_supremalPotential_eq
    (D := diagonalInverseDomain b β) (T := diagonalInverseLinearMap b β)
    (diagonalInverseLinearMap_isSymmetric b β)
    hmax

omit [CompleteSpace H] in
/-- Helper for Example 20.41: dividing the coordinates of `x` by `√(β n)` gives a square-summable
sequence exactly when `∑ (β n)⁻¹ * (x n) ^ 2` converges. -/
private theorem memℓp_inv_sqrt_weight_iff (x : H) :
    Memℓp (fun n ↦ (√(β n : ℝ))⁻¹ * b.repr x n) 2 ↔
      Summable fun n ↦ (β n : ℝ)⁻¹ * b.repr x n ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine summable_congr fun n ↦ ?_
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow,
    Real.sq_sqrt (weight_pos β n).le]

/-- Helper for Example 20.41: truncating `x` to finitely many coordinates `s` gives a branch of
the potential with value `(1 / 2) * ∑ n ∈ s, (β n)⁻¹ * (x n) ^ 2`. -/
private theorem half_sum_le_diagonalInversePotential (x : H) (s : Finset ℕ) :
    (((1 / 2 : ℝ) * ∑ n ∈ s, (β n : ℝ)⁻¹ * b.repr x n ^ 2 : ℝ) : EReal) ≤
      supremalPotential (diagonalInverseDomain b β) (diagonalInverseLinearMap b β) x := by
  let y : diagonalInverseDomain b β := ⟨∑ n ∈ s, b.repr x n • b n,
    Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (basis_mem_diagonalInverseDomain b β n)⟩
  have hy : ∀ n, b.repr (y : H) n = if n ∈ s then b.repr x n else 0 := fun n ↦ by
    rw [HilbertBasis.repr_apply_apply, inner_sum]
    simp [inner_smul_right, orthonormal_iff_ite.1 b.orthonormal]
  -- Pairing with `A y` only sees the coordinates in `s`.
  have hpair : ∀ z : H, (∀ n ∈ s, b.repr z n = b.repr x n) →
      ⟪z, diagonalInverseLinearMap b β y⟫_ℝ = ∑ n ∈ s, (β n : ℝ)⁻¹ * b.repr x n ^ 2 := by
    intro z hz
    have hfinite : HasSum (fun n ↦ b.repr z n * b.repr (diagonalInverseLinearMap b β y) n)
        (∑ n ∈ s, b.repr z n * b.repr (diagonalInverseLinearMap b β y) n) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hy, hn]
    rw [(hasSum_repr_mul_repr b z (diagonalInverseLinearMap b β y)).unique hfinite]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [repr_diagonalInverseLinearMap_apply, hy, if_pos hn, hz n hn]
    ring
  rw [diagonalInversePotential_apply]
  refine le_trans (le_of_eq ?_) (le_iSup _ y)
  rw [hpair x fun n _ ↦ rfl, hpair y fun n hn ↦ by rw [hy, if_pos hn]]
  congr 1
  ring

-- Proof sketch: in coordinates, the branch of the potential given by `y` equals
-- `∑ (β n)⁻¹ * (x n * y n - (y n) ^ 2 / 2)`, which is at most `(1 / 2) * ∑ (β n)⁻¹ * (x n) ^ 2`.
-- The finite truncations of `x` show that this bound is the supremum, so the potential is finite
-- at `x` exactly when the last series converges.
/-- For the inverse diagonal operator, the canonical potential is finite exactly on the domain of
the square root of `A`: the vectors whose coordinates remain square summable after division by
`√(β n)`. This subspace contains `diagonalInverseDomain b β`, and it is strictly larger when
`β n → 0`. -/
theorem effectiveDomain_diagonalInversePotential_eq :
    effectiveDomain
        (supremalPotential
          (diagonalInverseDomain b β) (diagonalInverseLinearMap b β)) =
      {x : H | Memℓp (fun n ↦ (√(β n : ℝ))⁻¹ * b.repr x n) 2} := by
  ext x
  rw [mem_effectiveDomain_iff, Set.mem_setOf_eq, memℓp_inv_sqrt_weight_iff]
  constructor
  · intro hx
    -- The partial sums are bounded by twice the finite value of the potential.
    set M := (supremalPotential
      (diagonalInverseDomain b β) (diagonalInverseLinearMap b β) x : EReal).toReal with hM
    refine summable_of_sum_le (c := 2 * M)
      (fun n ↦ mul_nonneg (inv_nonneg.2 (weight_pos β n).le) (sq_nonneg _)) fun s ↦ ?_
    have hs := (half_sum_le_diagonalInversePotential b β x s).trans (EReal.le_coe_toReal hx.ne)
    rw [← hM, EReal.coe_le_coe_iff] at hs
    linarith
  · intro hx
    refine lt_of_le_of_lt ?_
      (EReal.coe_lt_top ((1 / 2 : ℝ) * ∑' n, (β n : ℝ)⁻¹ * b.repr x n ^ 2))
    rw [diagonalInversePotential_apply]
    refine iSup_le fun y ↦ EReal.coe_le_coe_iff.2 ?_
    -- Compare the two series termwise by completing the square.
    refine hasSum_le (fun n ↦ ?_)
      ((hasSum_repr_mul_repr b x (diagonalInverseLinearMap b β y)).sub
        ((hasSum_repr_mul_repr b (y : H) (diagonalInverseLinearMap b β y)).mul_left (1 / 2)))
      (hx.hasSum.mul_left (1 / 2))
    rw [repr_diagonalInverseLinearMap_apply]
    nlinarith [mul_nonneg (inv_nonneg.2 (weight_pos β n).le)
      (sq_nonneg (b.repr x n - b.repr (y : H) n))]

-- Proof sketch: for a linear subspace `D`, the translated set `D - {x}` is again `D` at every
-- point `x ∈ D`, so `x ∈ core D` would force `cone D = univ`. For a proper submodule this is
-- impossible, because `cone D = D`.
/-- The inverse diagonal domain has empty algebraic core as soon as it is a proper subspace. -/
theorem diagonalInverseDomain_core_eq_empty
    (hproper : (diagonalInverseDomain b β : Set H) ≠ Set.univ) :
    Set.core (diagonalInverseDomain b β : Set H) = ∅ := by
  -- Use the defining cone criterion for `core` and the fact that a translated
  -- submodule is itself.
  ext x
  constructor
  · intro hx
    rcases Set.mem_core_iff.mp hx with ⟨hxD, hcone⟩
    have htranslate :
        ((diagonalInverseDomain b β : Set H) - ({x} : Set H)) =
          (diagonalInverseDomain b β : Set H) := by
      ext y
      constructor
      · rintro ⟨z, hz, w, hw, hzw⟩
        rw [Set.mem_singleton_iff] at hw
        subst w
        have hy : z - x ∈ diagonalInverseDomain b β :=
          (diagonalInverseDomain b β).sub_mem hz hxD
        simpa [hzw] using hy
      · intro hy
        refine Set.mem_sub.2 ?_
        refine ⟨y + x, (diagonalInverseDomain b β).add_mem hy hxD, x, by simp, ?_⟩
        abel
    have hfull : (diagonalInverseDomain b β : Set H) = Set.univ := by
      rw [htranslate, cone_eq_self_of_submodule] at hcone
      exact hcone
    exact (hproper hfull).elim
  · intro hx
    exact False.elim (Set.notMem_empty x hx)

/-- Helper for Example 20.41: the square roots of the weights, again as positive weights. -/
private def sqrtWeight (β : ℕ → NNRealˣ) (n : ℕ) : NNRealˣ :=
  Units.mk0 (NNReal.sqrt (β n)) (by simp)

/-- Helper for Example 20.41: the square-root weights are the real square roots. -/
private theorem coe_sqrtWeight (n : ℕ) : (sqrtWeight β n : ℝ) = √(β n : ℝ) := by
  simp [sqrtWeight]

/-- Helper for Example 20.41: the effective domain of the potential is the inverse domain attached
to the square roots of the weights; in particular it is a linear subspace. -/
private theorem effectiveDomain_eq_diagonalInverseDomain_sqrtWeight :
    effectiveDomain
        (supremalPotential
          (diagonalInverseDomain b β) (diagonalInverseLinearMap b β)) =
      (diagonalInverseDomain b (sqrtWeight β) : Set H) := by
  rw [effectiveDomain_diagonalInversePotential_eq]
  ext x
  simp only [Set.mem_setOf_eq, SetLike.mem_coe, mem_diagonalInverseDomain, coe_sqrtWeight]

omit [CompleteSpace H] in
/-- Helper for Example 20.41: if `dom A` is proper, so is the domain of the square root of `A`,
because dividing twice by `√(β n)` is dividing once by `β n`. -/
private theorem diagonalInverseDomain_sqrtWeight_ne_univ
    (hproper : (diagonalInverseDomain b β : Set H) ≠ Set.univ) :
    (diagonalInverseDomain b (sqrtWeight β) : Set H) ≠ Set.univ := by
  intro hfull
  have hmem : ∀ x : H, x ∈ diagonalInverseDomain b (sqrtWeight β) := fun x ↦ by
    rw [← SetLike.mem_coe, hfull]
    exact Set.mem_univ x
  refine hproper (Set.eq_univ_of_forall fun x ↦ ?_)
  have htwice := hmem (diagonalInverseLinearMap b (sqrtWeight β) ⟨x, hmem x⟩)
  rw [mem_diagonalInverseDomain] at htwice
  rw [SetLike.mem_coe, mem_diagonalInverseDomain]
  convert htwice using 2 with n
  rw [repr_diagonalInverseLinearMap_apply, coe_sqrtWeight, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (weight_pos β n).le]

omit [CompleteSpace H] in
/-- Helper for Example 20.41: a function whose effective domain is a linear subspace can only be
Gâteaux differentiable somewhere if it is finite everywhere. -/
private theorem submodule_eq_univ_of_gateauxDifferentiableAt
    {f : H → Set.Ioi (⊥ : EReal)} {V : Submodule ℝ H} (hV : effectiveDomain f = V) {x : H}
    (hdiff : GateauxDifferentiableAt f x) :
    (V : Set H) = Set.univ := by
  obtain ⟨A, hA⟩ := hdiff
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨hx, hlim⟩ := hA y
  -- The limit in the direction `y` is finite, so some difference quotient is not `⊤`.
  obtain ⟨α, hquot, hα⟩ :=
    ((hlim.eventually_lt_const (EReal.coe_lt_top _)).and self_mem_nhdsWithin).exists
  have hα0 : 0 < α := hα
  have hdom : x + α • y ∈ effectiveDomain f := by
    by_contra hnot
    rw [mem_effectiveDomain_iff, not_lt, top_le_iff] at hnot
    rw [hnot, EReal.top_sub (mem_effectiveDomain_iff.1 hx).ne,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hα0) (EReal.coe_ne_top α)] at hquot
    exact lt_irrefl _ hquot
  -- Both `x` and `x + α • y` lie in the subspace `V`, hence so does `y`.
  rw [hV] at hx hdom
  have hαy : α • y ∈ V := by simpa using V.sub_mem hdom hx
  exact (V.smul_mem_iff hα0.ne').1 hαy

-- Proof sketch: the effective domain of the potential is the domain of the square root of `A`.
-- The empty-interior hypothesis makes `dom A` a proper subspace, and then the domain of the
-- square root is a proper subspace as well. If the potential were Gâteaux differentiable at `x`,
-- then it would be finite at `x` and at `x + α • y` for every direction `y` and some `α > 0`, so
-- this subspace would contain every `y`, a contradiction.
/-- The canonical potential of the inverse diagonal map is nowhere Gâteaux differentiable
in the source Chapter 17 `]-∞,+∞]`-valued sense once the inverse diagonal domain has empty
interior. -/
theorem diagonalInversePotential_nowhere_gateauxDifferentiable
    (hinterior : interior (diagonalInverseDomain b β : Set H) = ∅)
    (x : H) :
    ¬ GateauxDifferentiableAt
      (supremalPotential
        (diagonalInverseDomain b β) (diagonalInverseLinearMap b β)) x := by
  intro hdiff
  have hproper : (diagonalInverseDomain b β : Set H) ≠ Set.univ := by
    intro hfull
    rw [hfull, interior_univ] at hinterior
    exact Set.empty_ne_univ hinterior.symm
  -- Gâteaux differentiability would make the proper subspace `effectiveDomain f` all of `H`.
  exact diagonalInverseDomain_sqrtWeight_ne_univ b β hproper
    (submodule_eq_univ_of_gateauxDifferentiableAt
      (effectiveDomain_eq_diagonalInverseDomain_sqrtWeight b β) hdiff)

end

end Inverse

end HilbertBasis
