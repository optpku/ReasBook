/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Matrix.Frobenius
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_1
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import ReasLib.Analysis.Matrix.Norm
import ReasLib.Analysis.Matrix.InducedNorm
import ReasLib.Analysis.Matrix.LpOperatorNorm
import ReasLib.Analysis.Matrix.WeightedNorm

open Matrix
open scoped BigOperators Matrix

-- This file builds on the Chapter 1 vector-norm owner from `Definition_1_2_1` and adds only the
-- matrix-norm-specific source-facing definitions and companion statements used in the sequel.

variable {n : ℕ}

#check @_root_.IsMatrixNorm

#check @_root_.isMatrixNorm_iff

section FrobeniusAsMatrixNorm

open scoped Matrix.Norms.Frobenius

#check @_root_.instIsMatrixNormFrobenius

end FrobeniusAsMatrixNorm

#check @_root_.inducedMatrixNorm

#check @_root_.inducedMatrixNorm_eq_sSup_ratio

/-- Helper for Chapter01 Definition 1.2.2: a genuine wrapper around `Fin n → ℝ` so theorem-local
custom norms do not conflict with the standard product norm on function spaces. -/
structure WrappedFinVec (n : ℕ) where
  val : Fin n → ℝ

namespace WrappedFinVec

/-- Helper for Chapter01 Definition 1.2.2: wrapper vectors are equal when their coordinate
functions agree. -/
@[ext] theorem ext {n : ℕ} {x y : WrappedFinVec n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Helper for Chapter01 Definition 1.2.2: unwraps a wrapped coordinate vector. -/
def equiv (n : ℕ) : WrappedFinVec n ≃ (Fin n → ℝ) where
  toFun := WrappedFinVec.val
  invFun := fun x ↦ ⟨x⟩
  left_inv := by
    intro x
    cases x
    rfl
  right_inv := by
    intro x
    rfl

instance (n : ℕ) : AddCommGroup (WrappedFinVec n) := (equiv n).addCommGroup

instance (n : ℕ) : Module ℝ (WrappedFinVec n) := (equiv n).module ℝ

@[simp] theorem val_zero {n : ℕ} : (0 : WrappedFinVec n).val = 0 := rfl

@[simp] theorem val_add {n : ℕ} (x y : WrappedFinVec n) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg {n : ℕ} (x : WrappedFinVec n) : (-x).val = -x.val := rfl

@[simp] theorem val_sub {n : ℕ} (x y : WrappedFinVec n) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul {n : ℕ} (a : ℝ) (x : WrappedFinVec n) : (a • x).val = a • x.val := rfl

/-- Helper for Chapter01 Definition 1.2.2: the wrapper is linearly equivalent to the underlying
coordinate space. -/
def linearEquiv (n : ℕ) : WrappedFinVec n ≃ₗ[ℝ] (Fin n → ℝ) where
  __ := equiv n
  map_add' := by
    intro x y
    rfl
  map_smul' := by
    intro a x
    rfl

instance (n : ℕ) : FiniteDimensional ℝ (WrappedFinVec n) := by
  -- The wrapper is just a rebundling of the finite-dimensional coordinate space.
  exact (linearEquiv n).symm.finiteDimensional

end WrappedFinVec

/-- Helper for Chapter01 Definition 1.2.2: repackage a vector norm as an additive group norm on the
wrapper type so the custom norm becomes the ambient norm. -/
noncomputable def wrappedVectorNorm {n : ℕ} (vectorNorm : (Fin n → ℝ) → ℝ)
    [IsVectorNorm vectorNorm] : AddGroupNorm (WrappedFinVec n) :=
  { toFun := fun x ↦ vectorNorm x.val
    map_zero' := by
      simpa using IsVectorNorm.map_zero (f := vectorNorm) inferInstance
    add_le' := fun x y ↦ by
      simpa using IsVectorNorm.add_le (f := vectorNorm) x.val y.val
    neg' := fun x ↦ by
      simpa using IsVectorNorm.map_neg (f := vectorNorm) inferInstance x.val
    eq_zero_of_map_eq_zero' := fun x hx ↦ by
      apply WrappedFinVec.ext
      exact (IsVectorNorm.eq_zero_iff (f := vectorNorm) x.val).1 hx }

/-- Helper for Chapter01 Definition 1.2.2: transport matrix-vector multiplication to the wrapper
types carrying the custom norms. -/
noncomputable def wrappedMulVecLinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    WrappedFinVec n →ₗ[ℝ] WrappedFinVec m where
  toFun := fun x ↦ ⟨A *ᵥ x.val⟩
  map_add' x y := by
    -- The wrapped map is still the usual matrix-vector multiplication on coordinates.
    apply WrappedFinVec.ext
    simp [Matrix.mulVec_add]
  map_smul' a x := by
    -- Scalar compatibility is inherited from the coordinate-space matrix action.
    apply WrappedFinVec.ext
    simp [Matrix.mulVec_smul]

/-- Helper for Chapter01 Definition 1.2.2: evaluating the wrapped matrix action just unwraps to the
usual `mulVec`. -/
@[simp] theorem wrappedMulVecLinear_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : WrappedFinVec n) :
    (wrappedMulVecLinear A x).val = A *ᵥ x.val :=
  rfl

/-- Helper for Chapter01 Definition 1.2.2: matrix-vector multiplication is bounded by some global
constant for any pair of vector norms on finite-dimensional coordinate spaces. -/
theorem inducedMatrixNorm_has_mulVec_bound {m n : ℕ}
    (domainNorm : (Fin n → ℝ) → ℝ) (codomainNorm : (Fin m → ℝ) → ℝ)
    [hDomain : IsVectorNorm domainNorm] [hCodomain : IsVectorNorm codomainNorm]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin n → ℝ, codomainNorm (A *ᵥ x) ≤ C * domainNorm x := by
  let pDomain : AddGroupNorm (WrappedFinVec n) := wrappedVectorNorm domainNorm
  let pCodomain : AddGroupNorm (WrappedFinVec m) := wrappedVectorNorm codomainNorm
  letI : NormedAddCommGroup (WrappedFinVec n) := AddGroupNorm.toNormedAddCommGroup pDomain
  letI : NormedAddCommGroup (WrappedFinVec m) := AddGroupNorm.toNormedAddCommGroup pCodomain
  letI : NormedSpace ℝ (WrappedFinVec n) := {
    norm_smul_le := fun a x ↦ by
      -- The wrapped domain norm obeys the scalar rule by the source vector-norm axiom.
      change domainNorm (a • x.val) ≤ |a| * domainNorm x.val
      simpa using le_of_eq (hDomain.smul_eq a x.val)
  }
  letI : NormedSpace ℝ (WrappedFinVec m) := {
    norm_smul_le := fun a x ↦ by
      -- The wrapped codomain norm obeys the scalar rule by the source vector-norm axiom.
      change codomainNorm (a • x.val) ≤ |a| * codomainNorm x.val
      simpa using le_of_eq (hCodomain.smul_eq a x.val)
  }
  have hnorm_domain : ∀ x : WrappedFinVec n, ‖x‖ = domainNorm x.val := by
    intro x
    change @Norm.norm (WrappedFinVec n) (AddGroupNorm.toNormedAddGroup pDomain).toNorm x =
      domainNorm x.val
    rfl
  have hnorm_codomain : ∀ x : WrappedFinVec m, ‖x‖ = codomainNorm x.val := by
    intro x
    change @Norm.norm (WrappedFinVec m) (AddGroupNorm.toNormedAddGroup pCodomain).toNorm x =
      codomainNorm x.val
    rfl
  let T : WrappedFinVec n →ₗ[ℝ] WrappedFinVec m := wrappedMulVecLinear A
  -- Route correction: work on genuine wrapper types so the custom vector norms are the ambient
  -- norms, then extract a single global bound from finite-dimensional continuity.
  have hCont : Continuous T := LinearMap.continuous_of_finiteDimensional T
  rcases SemilinearMapClass.bound_of_continuous T hCont with ⟨C, hCpos, hC⟩
  refine ⟨C, hCpos.le, ?_⟩
  intro x
  let xWrapped : WrappedFinVec n := ⟨x⟩
  -- Unwrap the operator bound back to the source norms on coordinate vectors.
  simpa [xWrapped, T, hnorm_domain xWrapped, hnorm_codomain (T xWrapped)] using hC xWrapped

#check @_root_.Matrix.ratio_le_inducedMatrixNorm

#check @_root_.Matrix.inducedMatrixNorm_le_of_mulVec_bound

#check @_root_.Matrix.inducedMatrixNorm_nonneg

#check @_root_.Matrix.inducedMatrixNorm_mulVec_le

#check @_root_.inducedMatrixNorm_isMatrixNorm

#check @_root_.inducedMatrixNorm_one

#check @_root_.lpMatrixNorm

#check @_root_.Matrix.lpMatrixNormUnitSphereValues

#check @_root_.Matrix.mem_lpMatrixNormUnitSphereValues

#check @_root_.Matrix.lpMatrixNorm_eq_sup_ratio

/-- Helper for Chapter01 Definition 1.2.2: normalizing a nonzero vector by its `ℓ^p` norm puts it
on the `ℓ^p` unit sphere. -/
theorem lpNorm_inv_smul_eq_one {n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    lpNorm p ((lpNorm p x)⁻¹ • x) = 1 := by
  have hx_norm_ne : lpNorm p x ≠ 0 := by
    intro hx_zero
    exact hx ((IsVectorNorm.eq_zero_iff (f := lpNorm p) x).1 hx_zero)
  have hx_norm_pos : 0 < lpNorm p x := by
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := lpNorm p) x) (by simpa using hx_norm_ne.symm)
  -- Normalize the vector and use the scalar rule for the `ℓ^p` norm.
  calc
    lpNorm p ((lpNorm p x)⁻¹ • x) = |(lpNorm p x)⁻¹| * lpNorm p x := by
      simpa using IsVectorNorm.smul_eq (f := lpNorm p) (lpNorm p x)⁻¹ x
    _ = 1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hx_norm_pos.le), inv_mul_cancel₀ hx_norm_ne]

/-- Helper for Chapter01 Definition 1.2.2: the ratio at a nonzero vector equals the value of
`‖A x‖ₚ` on the normalized `ℓ^p` unit-sphere vector. -/
theorem lpNorm_mulVec_inv_smul_eq_ratio {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin n → ℝ} (hx : x ≠ 0) :
    lpNorm p (A *ᵥ ((lpNorm p x)⁻¹ • x)) = lpNorm p (A *ᵥ x) / lpNorm p x := by
  have hx_norm_ne : lpNorm p x ≠ 0 := by
    intro hx_zero
    exact hx ((IsVectorNorm.eq_zero_iff (f := lpNorm p) x).1 hx_zero)
  have hx_norm_pos : 0 < lpNorm p x := by
    exact lt_of_le_of_ne (IsVectorNorm.nonneg (f := lpNorm p) x) (by simpa using hx_norm_ne.symm)
  -- Move the normalizing scalar through `mulVec`, then read the result by absolute homogeneity.
  calc
    lpNorm p (A *ᵥ ((lpNorm p x)⁻¹ • x))
        = lpNorm p ((lpNorm p x)⁻¹ • (A *ᵥ x)) := by rw [Matrix.mulVec_smul]
    _ = |(lpNorm p x)⁻¹| * lpNorm p (A *ᵥ x) := by
          simpa using IsVectorNorm.smul_eq (f := lpNorm p) (lpNorm p x)⁻¹ (A *ᵥ x)
    _ = lpNorm p (A *ᵥ x) / lpNorm p x := by
          rw [abs_of_nonneg (inv_nonneg.mpr hx_norm_pos.le), div_eq_mul_inv, mul_comm]

/-- Helper for Chapter01 Definition 1.2.2: the unit-sphere value set of `‖A x‖ₚ` is compact after
installing `lpNorm p` as the wrapped ambient norm. -/
theorem lpMatrixNormUnitSphereValues_isCompact {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsCompact (lpMatrixNormUnitSphereValues p A) := by
  let pWrapped : AddGroupNorm (WrappedFinVec n) := wrappedVectorNorm (lpNorm p)
  let qWrapped : AddGroupNorm (WrappedFinVec m) := wrappedVectorNorm (lpNorm p)
  letI : NormedAddCommGroup (WrappedFinVec n) := AddGroupNorm.toNormedAddCommGroup pWrapped
  letI : NormedAddCommGroup (WrappedFinVec m) := AddGroupNorm.toNormedAddCommGroup qWrapped
  letI : NormedSpace ℝ (WrappedFinVec n) := {
    norm_smul_le := fun a x ↦ by
      -- The wrapped `ℓ^p` norm inherits absolute homogeneity from the vector norm.
      change lpNorm p (a • x.val) ≤ |a| * lpNorm p x.val
      simpa using le_of_eq (IsVectorNorm.smul_eq (f := lpNorm p) a x.val)
  }
  letI : NormedSpace ℝ (WrappedFinVec m) := {
    norm_smul_le := fun a x ↦ by
      -- The wrapped codomain uses the same `ℓ^p` norm, so the same scalar rule applies.
      change lpNorm p (a • x.val) ≤ |a| * lpNorm p x.val
      simpa using le_of_eq (IsVectorNorm.smul_eq (f := lpNorm p) a x.val)
  }
  letI : ProperSpace (WrappedFinVec n) := FiniteDimensional.proper ℝ (WrappedFinVec n)
  let unitSphere : Set (WrappedFinVec n) := Metric.sphere (0 : WrappedFinVec n) 1
  let valueMap : WrappedFinVec n → ℝ := fun x ↦ ‖wrappedMulVecLinear A x‖
  have hnorm_domain : ∀ x : WrappedFinVec n, ‖x‖ = lpNorm p x.val := by
    intro x
    change @Norm.norm (WrappedFinVec n) (AddGroupNorm.toNormedAddGroup pWrapped).toNorm x =
      lpNorm p x.val
    rfl
  have hnorm_codomain : ∀ y : WrappedFinVec m, ‖y‖ = lpNorm p y.val := by
    intro y
    change @Norm.norm (WrappedFinVec m) (AddGroupNorm.toNormedAddGroup qWrapped).toNorm y =
      lpNorm p y.val
    rfl
  have hContLinear : Continuous (wrappedMulVecLinear A) :=
    LinearMap.continuous_of_finiteDimensional (wrappedMulVecLinear A)
  have hContValueMap : ContinuousOn valueMap unitSphere := by
    have hContNorm : Continuous fun x : WrappedFinVec n ↦ ‖wrappedMulVecLinear A x‖ :=
      continuous_norm.comp hContLinear
    exact hContNorm.continuousOn
  have hUnitSphereCompact : IsCompact unitSphere := by
    -- Route correction: compactness belongs to the wrapped `ℓ^p` unit sphere, not the default
    -- product sphere on functions.
    simpa [unitSphere, hnorm_domain] using isCompact_sphere (0 : WrappedFinVec n) (1 : ℝ)
  have hImage :
      valueMap '' unitSphere = lpMatrixNormUnitSphereValues p A := by
    ext r
    constructor
    · rintro ⟨x, hx, hr⟩
      have hx_norm : ‖x‖ = (1 : ℝ) := by
        change x ∈ Metric.sphere (0 : WrappedFinVec n) 1 at hx
        simpa using (mem_sphere_iff_norm.mp hx)
      refine ⟨x.val, ?_, ?_⟩
      -- Unwrap sphere membership to recover the unit `ℓ^p` constraint.
      · simpa [hnorm_domain x] using hx_norm
      · simpa [valueMap, wrappedMulVecLinear_apply,
          hnorm_codomain (wrappedMulVecLinear A x)] using hr.symm
    · rintro ⟨x, hx, hr⟩
      have hx_norm : ‖(⟨x⟩ : WrappedFinVec n)‖ = (1 : ℝ) := by
        simpa [hnorm_domain ⟨x⟩] using hx
      refine ⟨⟨x⟩, ?_, ?_⟩
      -- Wrap a unit `ℓ^p` vector back into the compact unit sphere.
      · change (⟨x⟩ : WrappedFinVec n) ∈ Metric.sphere (0 : WrappedFinVec n) 1
        have hx_dist : ‖(⟨x⟩ : WrappedFinVec n) - 0‖ = (1 : ℝ) := by
          simpa using hx_norm
        exact mem_sphere_iff_norm.mpr hx_dist
      · simpa [valueMap, wrappedMulVecLinear_apply,
          hnorm_codomain (wrappedMulVecLinear A ⟨x⟩)] using hr.symm
  -- The compact unit sphere maps continuously to the set of unit-sphere values.
  simpa [hImage] using hUnitSphereCompact.image_of_continuousOn hContValueMap

#check @_root_.Matrix.lpMatrixNorm_eq_sSup_unitSphereValues

/-- For Chapter01 Definition 1.2.2 (6), the induced `ℓ^p` matrix norm is the greatest value of
`‖A *ᵥ x‖ₚ` on the unit `ℓ^p` sphere. -/
theorem lpMatrixNorm_eq_max_on_unitSphere {m n : ℕ} (p : ENNReal) [Fact (1 ≤ p)]
    [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    IsGreatest (lpMatrixNormUnitSphereValues p A) (lpMatrixNorm p A) := by
  classical
  have hCompact : IsCompact (lpMatrixNormUnitSphereValues p A) :=
    lpMatrixNormUnitSphereValues_isCompact (p := p) A
  have hNonempty : (lpMatrixNormUnitSphereValues p A).Nonempty := by
    let i0 : Fin n := Classical.choice ‹Nonempty (Fin n)›
    let x0 : Fin n → ℝ := Pi.single i0 1
    have hx0_ne : x0 ≠ 0 := by
      intro hx0
      have hEval := congrArg (fun f => f i0) hx0
      simp [x0] at hEval
    refine ⟨lpNorm p (A *ᵥ ((lpNorm p x0)⁻¹ • x0)), ?_⟩
    -- Route correction: produce a genuine unit-sphere witness before invoking compact extrema.
    exact ⟨(lpNorm p x0)⁻¹ • x0, lpNorm_inv_smul_eq_one (p := p) hx0_ne, rfl⟩
  -- Once the unit-sphere value set is compact, its supremum is attained.
  simpa [lpMatrixNorm_eq_sSup_unitSphereValues (p := p) A] using hCompact.isGreatest_sSup hNonempty

#check @_root_.Matrix.IsLpUnitSphereMinimizer

#check @_root_.Matrix.isLpUnitSphereMinimizer_iff

#check @_root_.Matrix.IsLpMatrixNormInverseWitness

#check @_root_.Matrix.isLpMatrixNormInverseWitness_iff

#check @_root_.Matrix.exists_isLpUnitSphereMinimizer_of_isUnit

#check @_root_.Matrix.lpMatrixNorm_inv_eq_inv_min_ratio

section LinftyOperatorNorm

open scoped Matrix.Norms.Operator

/-- Helper for Chapter01 Definition 1.2.2: mathlib's `ℓ^∞` operator norm is the textbook maximum
row-sum formula written over `ℝ`. -/
theorem linftyOpNorm_eq_maxRowSumReal {m n : ℕ} [Nonempty (Fin m)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|) := by
  obtain ⟨i0, -, hi0⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|)
  have hEqNN :
      (Finset.univ : Finset (Fin m)).sup (fun i : Fin m ↦ ∑ j : Fin n, ‖A i j‖₊) =
        ∑ j : Fin n, ‖A i0 j‖₊ := by
    apply le_antisymm
    · refine Finset.sup_le ?_
      intro i _hi
      have hleReal : ∑ j : Fin n, |A i j| ≤ ∑ j : Fin n, |A i0 j| := by
        calc
          ∑ j : Fin n, |A i j|
              ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|) :=
                Finset.le_sup' (s := Finset.univ)
                  (f := fun i : Fin m ↦ ∑ j : Fin n, |A i j|) (h := Finset.mem_univ i)
          _ = ∑ j : Fin n, |A i0 j| := hi0
      exact NNReal.coe_le_coe.mp (by
        simpa [NNReal.coe_sum, Real.norm_eq_abs] using hleReal)
    · exact Finset.le_sup (s := Finset.univ)
        (f := fun i : Fin m ↦ ∑ j : Fin n, ‖A i j‖₊) (Finset.mem_univ i0)
  -- Route correction: identify the `ℝ≥0` row-sup with the maximizing row, then cast once.
  conv_lhs =>
    rw [Matrix.linfty_opNorm_def, hEqNN]
  calc
    (↑(∑ j : Fin n, ‖A i0 j‖₊) : ℝ) = ∑ j : Fin n, |A i0 j| := by
      simp [NNReal.coe_sum, Real.norm_eq_abs]
    _ = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin m ↦ ∑ j : Fin n, |A i j|) := hi0.symm

#check @_root_.Matrix.linftyMatrixNorm_eq_operatorNorm

/-- Helper for Chapter01 Definition 1.2.2: the induced `ℓ^1` matrix norm is bounded above by the
maximum absolute column sum. -/
theorem l1MatrixNorm_le_maxColumnSum {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    lpMatrixNorm (1 : ENNReal) A ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|) := by
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|)
  have hCnonneg : 0 ≤ C := by
    obtain ⟨j0, -, hj0⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|)
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, |A i j0| :=
      Finset.sum_nonneg fun i _hi ↦ abs_nonneg (A i j0)
    simpa [C, hj0] using hsum_nonneg
  refine inducedMatrixNorm_le_of_mulVec_bound
    (domainNorm := lpNorm (1 : ENNReal)) (codomainNorm := lpNorm (1 : ENNReal))
    (A := A) (C := C) hCnonneg ?_
  intro x
  have hx :
      ‖A *ᵥ x‖₁ ≤ C * ‖x‖₁ := by
    -- Estimate each row by the triangle inequality, then factor out the maximal column sum.
    calc
      ‖A *ᵥ x‖₁ = ∑ i : Fin m, |(A *ᵥ x) i| := l1Norm_eq_sum_abs _
      _ = ∑ i : Fin m, |∑ j : Fin n, A i j * x j| := by
            simp [Matrix.mulVec_eq_sum, mul_comm]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j * x j| := by
            refine Finset.sum_le_sum ?_
            intro i _hi
            simpa using
              (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun j : Fin n ↦ A i j * x j))
      _ = ∑ j : Fin n, (∑ i : Fin m, |A i j|) * |x j| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro j _hj
            simp [abs_mul, Finset.mul_sum, mul_comm]
      _ ≤ ∑ j : Fin n, C * |x j| := by
            refine Finset.sum_le_sum ?_
            intro j _hj
            have hjC : ∑ i : Fin m, |A i j| ≤ C := by
              simpa [C] using
                (Finset.le_sup' (s := Finset.univ)
                  (f := fun j : Fin n ↦ ∑ i : Fin m, |A i j|)
                  (h := Finset.mem_univ j))
            exact mul_le_mul_of_nonneg_right
              hjC
              (abs_nonneg (x j))
      _ = C * ∑ j : Fin n, |x j| := by rw [← Finset.mul_sum]
      _ = C * ‖x‖₁ := by rw [l1Norm_eq_sum_abs]
  -- Return to the subordinate-norm owner after proving the source-facing `ℓ¹` estimate.
  simpa [lpMatrixNorm, l1Norm, lpNorm] using hx

/-- Helper for Chapter01 Definition 1.2.2: a maximizing column gives a lower bound for the induced
`ℓ^1` matrix norm. -/
theorem maxColumnSum_le_l1MatrixNorm {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|) ≤
      lpMatrixNorm (1 : ENNReal) A := by
  obtain ⟨j0, -, hj0⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ ∑ i : Fin m, |A i j|)
  let e : Fin n → ℝ := Pi.single j0 1
  have he : e ≠ 0 := by
    intro heq
    have hEval := congrArg (fun f => f j0) heq
    simp [e] at hEval
  have he_norm : lpNorm (1 : ENNReal) e = 1 := by
    change ‖e‖₁ = 1
    rw [l1Norm_eq_sum_abs]
    rw [Finset.sum_eq_single j0]
    · simp [e]
    · intro b _hb hbj0
      simp [e, Pi.single_eq_of_ne hbj0]
    · intro hj0
      exact False.elim (hj0 (Finset.mem_univ j0))
  -- Test the operator norm on the maximizing basis vector `e_{j0}`.
  rw [hj0]
  calc
    ∑ i : Fin m, |A i j0|
        = lpNorm (1 : ENNReal) (A *ᵥ e) / lpNorm (1 : ENNReal) e := by
            rw [he_norm, div_one, Matrix.mulVec_single_one]
            simpa [l1Norm, lpNorm] using (l1Norm_eq_sum_abs (A.col j0)).symm
    _ ≤ inducedMatrixNorm (lpNorm (1 : ENNReal)) (lpNorm (1 : ENNReal)) A :=
          ratio_le_inducedMatrixNorm
            (domainNorm := lpNorm (1 : ENNReal))
            (codomainNorm := lpNorm (1 : ENNReal))
            (A := A) (x := e) he

#check @_root_.Matrix.l1MatrixNorm_eq_max_columnSum

#check @_root_.Matrix.linftyMatrixNorm_eq_max_rowSum

end LinftyOperatorNorm

open scoped Matrix.Norms.L2Operator

#check @_root_.l2MatrixNorm_eq_l2OperatorNorm

#check @_root_.Matrix.IsL2MatrixNormMaxEigenvalueWitness

#check @_root_.Matrix.isL2MatrixNormMaxEigenvalueWitness_iff

/-- Helper for Chapter01 Definition 1.2.2: the first ordered eigenvalue of `Aᵀ * A` is a greatest
real root of the characteristic polynomial, and it is nonnegative. -/
theorem transposeMulGreatestRoot {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ 0 ≤ μ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hB : B.IsHermitian := by
    -- `Aᵀ * A` is Hermitian over `ℝ`, so its ordered eigenvalue list matches the real roots.
    simpa [B] using Matrix.isHermitian_conjTranspose_mul_self A
  let j0 : Fin n := ⟨0, by
    simpa using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)› : 0 < Fintype.card (Fin n))⟩
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)›⟩
  have hGreatest : IsGreatest B.charpoly.roots.toFinset (hB.eigenvalues₀ i0) := by
    refine ⟨?_, ?_⟩
    · -- The first ordered eigenvalue appears among the characteristic roots.
      change hB.eigenvalues₀ i0 ∈ (B.charpoly.roots.toFinset : Finset ℝ)
      rw [Multiset.mem_toFinset, hB.roots_charpoly_eq_eigenvalues₀]
      refine Multiset.mem_map.2 ?_
      exact ⟨i0, by simp, rfl⟩
    · intro x hx
      -- Any real characteristic root is one of the ordered eigenvalues, so antitonicity makes it
      -- at most the first entry.
      change x ∈ (B.charpoly.roots.toFinset : Finset ℝ) at hx
      rw [Multiset.mem_toFinset, hB.roots_charpoly_eq_eigenvalues₀] at hx
      rcases Multiset.mem_map.1 hx with ⟨i, _hi, hix⟩
      have hi0 : i0 ≤ i := by
        simp [i0]
      have hanti : hB.eigenvalues₀ i ≤ hB.eigenvalues₀ i0 := hB.eigenvalues₀_antitone hi0
      have hx_eq : x = hB.eigenvalues₀ i := by
        exact hix.symm
      rw [hx_eq]
      exact hanti
  refine ⟨hB.eigenvalues₀ i0, hGreatest, ?_⟩
  -- Positivity of `Aᵀ * A` makes every eigenvalue nonnegative, so the greatest one is too.
  have hnonneg : 0 ≤ hB.eigenvalues j0 := by
    simpa [B] using Matrix.eigenvalues_conjTranspose_mul_self_nonneg A j0
  have hj0_mem : hB.eigenvalues j0 ∈ (B.charpoly.roots.toFinset : Finset ℝ) := by
    rw [Multiset.mem_toFinset, hB.roots_charpoly_eq_eigenvalues]
    refine Multiset.mem_map.2 ?_
    exact ⟨j0, by simp, by simp⟩
  exact le_trans hnonneg (hGreatest.2 hj0_mem)

/-- Helper for Chapter01 Definition 1.2.2: unitary conjugation preserves the `ℓ²` operator norm
of a real square matrix. -/
theorem l2OpNormOrthogonalConjEq {n : ℕ} [Nonempty (Fin n)]
    (U : Matrix.unitaryGroup (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖ = ‖B‖ := by
  have hU_norm : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := CStarRing.norm_of_mem_unitary U.2
  have hUtranspose_norm : ‖((U : Matrix (Fin n) (Fin n) ℝ)ᵀ)‖ = 1 := by
    -- The transpose of a real unitary matrix has the same `ℓ²` operator norm.
    calc
      ‖((U : Matrix (Fin n) (Fin n) ℝ)ᵀ)‖ = ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ := by
        simpa using Matrix.l2_opNorm_conjTranspose (U : Matrix (Fin n) (Fin n) ℝ)
      _ = 1 := hU_norm
  have hUstar_norm : ‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ = 1 := by
    change ‖((U : Matrix (Fin n) (Fin n) ℝ)ᵀ)‖ = 1
    exact hUtranspose_norm
  apply le_antisymm
  · -- First bound the conjugated matrix above by repeated submultiplicativity.
    calc
      ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖
          ≤ ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ :=
            Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖B‖) * ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
      _ = ‖B‖ := by simp [hU_norm, hUstar_norm]
  · have hUU :
        (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) =
          (1 : Matrix (Fin n) (Fin n) ℝ) := Unitary.mul_star_self_of_mem U.2
    have hRecover :
        (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B * U) *
          star (U : Matrix (Fin n) (Fin n) ℝ) = B := by
      -- Conjugating back by `U` and `U⋆` collapses to the identity matrix.
      calc
        (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B * U) *
            star (U : Matrix (Fin n) (Fin n) ℝ)
            = (U : Matrix (Fin n) (Fin n) ℝ) *
                ((star (U : Matrix (Fin n) (Fin n) ℝ) * B) * U) *
                star (U : Matrix (Fin n) (Fin n) ℝ) := by
                  simp [Matrix.mul_assoc]
        _ = (((U : Matrix (Fin n) (Fin n) ℝ) *
                (star (U : Matrix (Fin n) (Fin n) ℝ) * B)) *
              (U : Matrix (Fin n) (Fin n) ℝ)) *
              star (U : Matrix (Fin n) (Fin n) ℝ) := by
                simp [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B) *
              ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) := by
                simp [Matrix.mul_assoc]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B) := by
              rw [hUU, mul_one]
        _ = ((U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ)) * B := by
              rw [← Matrix.mul_assoc]
        _ = B := by rw [hUU, one_mul]
    -- Apply the same submultiplicative estimate to the conjugated-back expression.
    calc
      ‖B‖
          = ‖(U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B * U) *
              star (U : Matrix (Fin n) (Fin n) ℝ)‖ := by rw [hRecover]
      _ ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) * (star (U : Matrix (Fin n) (Fin n) ℝ) * B * U)‖ *
            ‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix (Fin n) (Fin n) ℝ)‖ *
            ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖) *
            ‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ := by
              gcongr
              exact Matrix.l2_opNorm_mul _ _
      _ = ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖ := by simp [hU_norm, hUstar_norm]

/-- Helper for Chapter01 Definition 1.2.2: for a nonnegative antitone diagonal, the `ℓ²`
operator norm is the first diagonal entry. -/
theorem l2OpNormDiagonalEqTopEntryOfNonnegAntitone {n : ℕ} [Nonempty (Fin n)]
    (d : Fin n → ℝ) (hdAnti : Antitone d) (hdNonneg : ∀ i, 0 ≤ d i) :
    let i0 : Fin n := ⟨0, by
      simpa using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)› : 0 < Fintype.card (Fin n))⟩
    ‖Matrix.diagonal d‖ = d i0 := by
  let i0 : Fin n := ⟨0, by
    simpa using (Fintype.card_pos_iff.mpr ‹Nonempty (Fin n)› : 0 < Fintype.card (Fin n))⟩
  rw [Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · -- The sup norm of the diagonal entries is bounded above by the first ordered value.
    rw [pi_norm_le_iff_of_nonneg (hdNonneg i0)]
    intro i
    have hi0 : i0 ≤ i := Nat.zero_le _
    have hle : d i ≤ d i0 := hdAnti hi0
    simpa [Real.norm_eq_abs, abs_of_nonneg (hdNonneg i)] using hle
  · -- The first entry itself is bounded by the ambient sup norm.
    have hcoord : ‖d i0‖ ≤ ‖d‖ := norm_le_pi_norm d i0
    simpa [Real.norm_eq_abs, abs_of_nonneg (hdNonneg i0)] using hcoord

/-- Helper for Chapter01 Definition 1.2.2: `Aᵀ * A` has a greatest real charpoly root, and that
greatest root is exactly the `ℓ²` operator norm of `Aᵀ * A`. -/
theorem transposeMulGreatestRootAndNorm {m n : ℕ} [Nonempty (Fin n)]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ μ : ℝ, IsGreatest (Aᵀ * A).charpoly.roots.toFinset μ ∧ ‖Aᵀ * A‖ = μ := by
  let B : Matrix (Fin n) (Fin n) ℝ := Aᵀ * A
  have hB : B.IsHermitian := by
    -- `Aᵀ * A` is Hermitian, so we can diagonalize it in an orthonormal eigenbasis.
    simpa [B] using Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix.unitaryGroup (Fin n) ℝ := hB.eigenvectorUnitary
  obtain ⟨μ, hμ_greatest, hμ_nonneg⟩ := transposeMulGreatestRoot A
  have hEigenNonneg : ∀ i : Fin n, 0 ≤ hB.eigenvalues i := by
    intro i
    simpa [B] using Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i
  have hEigenLe : ∀ i : Fin n, hB.eigenvalues i ≤ μ := by
    intro i
    have hi_mem : hB.eigenvalues i ∈ (B.charpoly.roots.toFinset : Finset ℝ) := by
      rw [Multiset.mem_toFinset, hB.roots_charpoly_eq_eigenvalues]
      refine Multiset.mem_map.2 ?_
      exact ⟨i, by simp, by simp⟩
    exact hμ_greatest.2 hi_mem
  have hμ_memEigen : ∃ i : Fin n, hB.eigenvalues i = μ := by
    have hμ_mem : μ ∈ (B.charpoly.roots.toFinset : Finset ℝ) := hμ_greatest.1
    rw [Multiset.mem_toFinset, hB.roots_charpoly_eq_eigenvalues] at hμ_mem
    rcases Multiset.mem_map.1 hμ_mem with ⟨i, _hi, hμi⟩
    refine ⟨i, ?_⟩
    simpa using hμi
  have hDiagNorm : ‖Matrix.diagonal hB.eigenvalues‖ = μ := by
    -- Every diagonal entry is bounded above by the greatest root `μ`, and one entry attains `μ`.
    rw [Matrix.l2_opNorm_diagonal]
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg hμ_nonneg]
      intro i
      simpa [Real.norm_eq_abs, abs_of_nonneg (hEigenNonneg i)] using hEigenLe i
    · rcases hμ_memEigen with ⟨i, hi⟩
      have hcoord : ‖hB.eigenvalues i‖ ≤ ‖hB.eigenvalues‖ := norm_le_pi_norm hB.eigenvalues i
      simpa [hi, Real.norm_eq_abs, abs_of_nonneg hμ_nonneg] using hcoord
  have hDiagEq :
      star (U : Matrix (Fin n) (Fin n) ℝ) * B * U = Matrix.diagonal hB.eigenvalues := by
    -- Route correction: stay on the matrix-level diagonalization theorem instead of unfolding
    -- `toLin'` transports.
    simpa [B, U, Matrix.IsHermitian.eigenvalues] using hB.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨μ, hμ_greatest, ?_⟩
  -- Transport the norm to the diagonal eigenvalue model, then identify the top entry with `μ`.
  calc
    ‖B‖ = ‖star (U : Matrix (Fin n) (Fin n) ℝ) * B * U‖ := by
      symm
      simpa [U] using l2OpNormOrthogonalConjEq (U := U) (B := B)
    _ = ‖Matrix.diagonal hB.eigenvalues‖ := by rw [hDiagEq]
    _ = μ := hDiagNorm

#check @_root_.Matrix.l2MatrixNorm_eq_sqrt_maxEigenvalue_transpose_mul

#check @_root_.MatrixNormConsistent

#check @_root_.matrixNormConsistent_iff

#check @_root_.Matrix.inducedMatrixNorm_consistent

#check @_root_.MatrixNormSubmultiplicative

#check @_root_.matrixNormSubmultiplicative_iff

#check @_root_.Matrix.inducedMatrixNorm_isSubmultiplicative

#check @_root_.lpMatrixNorm_isSubmultiplicative

#check @_root_.Matrix.IsLeftOrthogonallyInvariantMatrixNorm

#check @_root_.Matrix.isLeftOrthogonallyInvariantMatrixNorm_iff

section OperatorNorm

open scoped Matrix.Norms.Operator

#check @_root_.Matrix.linftyOperatorMatrixNorm_consistent

end OperatorNorm

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

#check @_root_.Matrix.l2OperatorMatrixNorm_consistent

#check @_root_.Matrix.l2OperatorMatrixNorm_mulVec_le

#check @_root_.Matrix.l2OperatorMatrixNorm_submultiplicative

/-- The induced `ℓ₂` matrix norm is a submultiplicative matrix norm on square matrices. -/
instance l2OperatorMatrixNorm_isSubmultiplicative {n : ℕ} :
    MatrixNormSubmultiplicative
      (lpMatrixNorm (2 : ENNReal) : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  -- This is the square specialization of the generic `ℓ^p` result at `p = 2`.
  simpa using (lpMatrixNorm_isSubmultiplicative (n := n) (p := (2 : ENNReal)))

#check @_root_.Matrix.l2OperatorMatrixNorm_isLeftOrthogonallyInvariant

end L2OperatorNorm

section FrobeniusNorm

open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator

/-- For Chapter01 Definition 1.2.2 (16), the Frobenius norm is the square root of the sum of the
squared entrywise absolute values. -/
theorem frobeniusMatrixNorm_eq {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, |A i j| ^ (2 : ℕ)) := by
  -- Rewrite mathlib's Frobenius `rpow` formula into the textbook square-root form.
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp [Real.norm_eq_abs, sq_abs]

/-- For Chapter01 Definition 1.2.2 (17), the Frobenius norm is the square root of `tr (Aᵀ A)`. -/
theorem frobeniusMatrixNorm_eq_sqrt_trace {m n : Type} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ = Real.sqrt (Matrix.trace (Aᵀ * A)) := by
  -- First rewrite the Frobenius norm as the entrywise sum of squares.
  rw [frobeniusMatrixNorm_eq]
  -- Then identify `trace (Aᵀ A)` with that same sum.
  congr 1
  simp_rw [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp [pow_two]

/-- The Frobenius norm is submultiplicative on compatible matrix products. -/
theorem frobeniusMatrixNorm_submultiplicative {l m n : Type}
    [Fintype l] [Fintype m] [Fintype n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  -- This is mathlib's Frobenius submultiplicativity theorem.
  simpa using Matrix.frobenius_norm_mul A B

#check @_root_.Matrix.frobeniusMatrixNorm_isSubmultiplicative

/-- Helper for Chapter01 Definition 1.2.2: the Frobenius norm is the square root of the sum of
the squared Euclidean column norms. -/
theorem frobeniusMatrixNorm_eq_sqrt_sum_columnL2Sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (∑ j : Fin n, ‖A.col j‖₂ ^ 2) := by
  have hcol :
      ∀ j : Fin n, ‖A.col j‖₂ ^ 2 = ∑ i : Fin m, |A i j| ^ (2 : ℕ) := by
    intro j
    rw [l2Norm_eq_sqrt_sum_sq]
    -- Square the Euclidean column norm to recover the entrywise sum of squares in that column.
    simpa using Real.sq_sqrt (Finset.sum_nonneg fun i _hi ↦ by
      exact sq_nonneg (A i j))
  -- Reindex the Frobenius entrywise square sum by columns and rewrite each column block.
  calc
    ‖A‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, |A i j| ^ (2 : ℕ)) := frobeniusMatrixNorm_eq A
    _ = Real.sqrt (∑ j : Fin n, ∑ i : Fin m, |A i j| ^ (2 : ℕ)) := by rw [Finset.sum_comm]
    _ = Real.sqrt (∑ j : Fin n, ‖A.col j‖₂ ^ 2) := by
          congr 1
          exact Finset.sum_congr rfl fun j _hj ↦ (hcol j).symm

/-- Helper for Chapter01 Definition 1.2.2: the Frobenius norm square is the sum of the squared
Euclidean column norms. -/
theorem frobeniusMatrixNorm_sq_eq_sum_columnL2Sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ j : Fin n, ‖A.col j‖₂ ^ 2 := by
  rw [frobeniusMatrixNorm_eq_sqrt_sum_columnL2Sq]
  -- The sum of squared Euclidean column norms is nonnegative, so squaring the square root
  -- returns the sum itself.
  exact Real.sq_sqrt (Finset.sum_nonneg fun j _hj ↦ sq_nonneg ‖A.col j‖₂)

/-- Helper for Chapter01 Definition 1.2.2: the Frobenius norm of `A * B` is controlled by the
spectral norm of `A` and the Frobenius norm of `B`. -/
theorem frobeniusMatrixNorm_mul_le_l2Left {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ := by
  have hA_nonneg : 0 ≤ lpMatrixNorm (2 : ENNReal) A :=
    inducedMatrixNorm_nonneg (lpNorm (2 : ENNReal)) (lpNorm (2 : ENNReal)) A
  have hTarget_nonneg : 0 ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ :=
    mul_nonneg hA_nonneg (norm_nonneg B)
  refine (sq_le_sq₀ (norm_nonneg _) hTarget_nonneg).1 ?_
  calc
    ‖A * B‖ ^ 2 = ∑ j : Fin n, ‖(A * B).col j‖₂ ^ 2 := by
          exact frobeniusMatrixNorm_sq_eq_sum_columnL2Sq (A * B)
    _ = ∑ j : Fin n, ‖A *ᵥ B.col j‖₂ ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rfl
    _ ≤ ∑ j : Fin n, (lpMatrixNorm (2 : ENNReal) A * ‖B.col j‖₂) ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro j _hj
          exact (sq_le_sq₀
            (l2Norm_isVectorNorm.nonneg _) (mul_nonneg hA_nonneg (l2Norm_isVectorNorm.nonneg _))).2
            (l2OperatorMatrixNorm_mulVec_le A (B.col j))
    _ = ∑ j : Fin n, (lpMatrixNorm (2 : ENNReal) A) ^ 2 * ‖B.col j‖₂ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          ring
    _ = (lpMatrixNorm (2 : ENNReal) A) ^ 2 * ∑ j : Fin n, ‖B.col j‖₂ ^ 2 := by
          rw [Finset.mul_sum]
    _ = (lpMatrixNorm (2 : ENNReal) A) ^ 2 * ‖B‖ ^ 2 := by
          rw [frobeniusMatrixNorm_sq_eq_sum_columnL2Sq]
    _ = (lpMatrixNorm (2 : ENNReal) A * ‖B‖) ^ 2 := by ring

/-- For Chapter01 Definition 1.2.2 (18), the Frobenius norm satisfies the mixed spectral/Frobenius
estimate `‖A B‖_F ≤ min {‖A‖₂ ‖B‖_F, ‖A‖_F ‖B‖₂}`. -/
theorem frobeniusMatrixNorm_mul_le_min {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖A * B‖ ≤
      min (lpMatrixNorm (2 : ENNReal) A * ‖B‖) (‖A‖ * lpMatrixNorm (2 : ENNReal) B) := by
  have hLeft : ‖A * B‖ ≤ lpMatrixNorm (2 : ENNReal) A * ‖B‖ :=
    frobeniusMatrixNorm_mul_le_l2Left A B
  have hRight :
      ‖A * B‖ ≤ ‖A‖ * lpMatrixNorm (2 : ENNReal) B := by
    -- Apply the left estimate to transposes and rewrite back using transpose invariance.
    have hBtranspose :
        lpMatrixNorm (2 : ENNReal) Bᵀ = lpMatrixNorm (2 : ENNReal) B := by
      rw [l2MatrixNorm_eq_l2OperatorNorm, l2MatrixNorm_eq_l2OperatorNorm]
      simpa using Matrix.l2_opNorm_conjTranspose B
    calc
      ‖A * B‖ = ‖Bᵀ * Aᵀ‖ := by
            rw [← Matrix.transpose_mul, Matrix.frobenius_norm_transpose]
      _ ≤ lpMatrixNorm (2 : ENNReal) Bᵀ * ‖Aᵀ‖ :=
            frobeniusMatrixNorm_mul_le_l2Left Bᵀ Aᵀ
      _ = ‖A‖ * lpMatrixNorm (2 : ENNReal) B := by
            rw [hBtranspose, Matrix.frobenius_norm_transpose, mul_comm]
  -- Both mixed bounds hold, so the minimum of the two also bounds `‖A * B‖`.
  exact le_min hLeft hRight

#check @_root_.Matrix.frobeniusMatrixNorm_isLeftOrthogonallyInvariant

#check @_root_.weightedFrobeniusNorm

#check @_root_.weightedFrobeniusNorm_eq

#check @_root_.Matrix.weightedFrobeniusNorm_isMatrixNorm_of_posDef

end FrobeniusNorm

section WeightedL2Norm

open scoped Matrix.Norms.L2Operator

#check @_root_.Matrix.weightedL2MatrixNorm

#check @_root_.Matrix.weightedL2MatrixNorm_eq

#check @_root_.Matrix.weightedL2MatrixNorm_isMatrixNorm_of_posDef

end WeightedL2Norm

#check @_root_.Matrix.changeOfBasisVectorNorm

#check @_root_.Matrix.changeOfBasisVectorNorm_apply

#check @_root_.Matrix.inducedMatrixNorm_changeOfBasis_eq

section TraceLemmas

-- Chapter01 Definition 1.2.2 (23): the canonical trace owner is `Matrix.trace`, whose definition
-- is the diagonal sum.
#check Matrix.trace

-- The trace is additive on square real matrices.
#check Matrix.trace_add

-- Chapter01 Definition 1.2.2 (24): linearity of the trace is provided by `Matrix.traceLinearMap`.
#check Matrix.traceLinearMap

-- Chapter01 Definition 1.2.2 (25): the trace is invariant under transpose.
#check Matrix.trace_transpose

-- Chapter01 Definition 1.2.2 (26): the trace satisfies the cyclic identity `tr (A B) = tr (B A)`.
#check Matrix.trace_mul_comm

/-- For Chapter01 Definition 1.2.2 (27), after complexification, the trace equals the sum of the
eigenvalues counted with multiplicity. -/
theorem matrixTrace_complexification_eq_sum_eigenvalues {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    ((Matrix.trace A : ℝ) : ℂ) =
      (A.map (algebraMap ℝ ℂ)).charpoly.roots.sum := by
  -- After complexification, the trace matches the complex trace entrywise.
  letI : IsAlgClosed ℂ := Complex.isAlgClosed
  rw [show ((Matrix.trace A : ℝ) : ℂ) = Matrix.trace (A.map (algebraMap ℝ ℂ)) by
    simp [Matrix.trace]]
  -- Then apply the standard trace/eigenvalue formula over an algebraically closed field.
  simpa using (Matrix.trace_eq_sum_roots_charpoly (A := A.map (algebraMap ℝ ℂ)))

end TraceLemmas
