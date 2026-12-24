/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.Matrix.Order
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Proposition_12_15
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap29.Proposition_29_37

open ERealFunction
open scoped InnerProductSpace

section

variable {N : ℕ}

/-- The quadratic objective from Example 29.39 on the Euclidean space `ℝ^N`. (On `Fin N → ℝ` with
its supremum distance the nearest point of a lower level set need not be unique.) -/
noncomputable def example29_39_quadratic
    (A : Matrix (Fin N) (Fin N) ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * dotProduct x (A.mulVec x) + dotProduct x u

/-- Evaluating `example29_39_quadratic` expands to the displayed quadratic-plus-affine formula. -/
@[simp] theorem example29_39_quadratic_apply
    (A : Matrix (Fin N) (Fin N) ℝ) (u x : EuclideanSpace ℝ (Fin N)) :
    example29_39_quadratic A u x =
      (1 / 2 : ℝ) * dotProduct x (A.mulVec x) + dotProduct x u := rfl

/-- Helper for Example 29.39: the quadratic objective lies above its linearization at `p`. -/
private lemma example29_39_quadratic_subgradient {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef) (u p y : EuclideanSpace ℝ (Fin N)) :
    ⟪y - p, WithLp.toLp 2 (A.mulVec p) + u⟫_ℝ + example29_39_quadratic A u p ≤
      example29_39_quadratic A u y := by
  have hnonneg : 0 ≤ dotProduct (y - p) (A.mulVec (y - p)) := by
    simpa using hA_psd.dotProduct_mulVec_nonneg (y - p).ofLp
  have hswap : dotProduct p (A.mulVec y) = dotProduct y (A.mulVec p) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA_symm.eq, dotProduct_comm]
  have hinner : ⟪y - p, WithLp.toLp 2 (A.mulVec p) + u⟫_ℝ =
      dotProduct y (A.mulVec p) - dotProduct p (A.mulVec p) +
        (dotProduct y u - dotProduct p u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, WithLp.ofLp_sub,
      WithLp.ofLp_add, dotProduct_add, sub_dotProduct, sub_dotProduct]
  rw [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    hswap] at hnonneg
  rw [hinner, example29_39_quadratic_apply, example29_39_quadratic_apply]
  linarith

/-- Helper for Example 29.39: the quadratic objective belongs to `Γ₀(ℝ^N)`. -/
private lemma example29_39_quadratic_mem_gammaZero {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef) (u : EuclideanSpace ℝ (Fin N)) :
    (example29_39_quadratic A u).toEReal ∈ Γ₀(EuclideanSpace ℝ (Fin N)) := by
  refine real_toEReal_mem_gammaZero_of_continuous_convexOn_univ _ ?_ ?_
  · unfold example29_39_quadratic
    fun_prop
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, m = a • x + b • y := ⟨_, rfl⟩
    rw [← hm]
    have hx := mul_le_mul_of_nonneg_left
      (example29_39_quadratic_subgradient hA_symm hA_psd u m x) ha
    have hy := mul_le_mul_of_nonneg_left
      (example29_39_quadratic_subgradient hA_symm hA_psd u m y) hb
    -- The linear parts cancel, because `m` is the convex combination.
    have hzero : a * ⟪x - m, WithLp.toLp 2 (A.mulVec m) + u⟫_ℝ +
        b * ⟪y - m, WithLp.toLp 2 (A.mulVec m) + u⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, smul_sub, smul_sub,
        sub_add_sub_comm, ← add_smul, hab, one_smul, ← hm, sub_self, inner_zero_left]
    have hsum : a * example29_39_quadratic A u m + b * example29_39_quadratic A u m =
        example29_39_quadratic A u m := by
      rw [← add_mul, hab, one_mul]
    rw [smul_eq_mul, smul_eq_mul]
    linarith

/-- Helper for Example 29.39: the proximal point of the scaled quadratic objective is given by the
matrix resolvent. -/
private lemma prox_example29_39_quadratic {A : Matrix (Fin N) (Fin N) ℝ}
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef) (u z : EuclideanSpace ℝ (Fin N)) (ν : PosReal) :
    Prox[ν, (example29_39_quadratic A u).toEReal,
      example29_39_quadratic_mem_gammaZero hA_symm hA_psd u] z =
      WithLp.toLp 2 (((1 : Matrix (Fin N) (Fin N) ℝ) + (ν : ℝ) • A)⁻¹.mulVec
        (z - (ν : ℝ) • u)) := by
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin N), p =
      WithLp.toLp 2 (((1 : Matrix (Fin N) (Fin N) ℝ) + (ν : ℝ) • A)⁻¹.mulVec
        (z - (ν : ℝ) • u)) := ⟨_, rfl⟩
  rw [← hp]
  have hunit : IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) + (ν : ℝ) • A).det :=
    (Matrix.PosDef.one.add_posSemidef (hA_psd.smul ν.2.le)).det_pos.ne'.isUnit
  have hsolve : ((1 : Matrix (Fin N) (Fin N) ℝ) + (ν : ℝ) • A).mulVec p =
      (z - (ν : ℝ) • u).ofLp := by
    rw [hp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit,
      Matrix.one_mulVec]
    rfl
  have hres : z - p = (ν : ℝ) • (WithLp.toLp 2 (A.mulVec p) + u) := by
    ext i
    have h := congrFun hsolve i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at h
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul] at h ⊢
    linarith
  refine ((eq_proximityOperator_iff_sub_mem_subdifferential
    (smul_mem_gammaZero _ (example29_39_quadratic_mem_gammaZero hA_symm hA_psd u) ν) z p).2
      ?_).symm
  rw [mem_subdifferential_iff]
  intro y
  have hreal : ⟪y - p, z - p⟫_ℝ + (ν : ℝ) * example29_39_quadratic A u p ≤
      (ν : ℝ) * example29_39_quadratic A u y := by
    rw [hres, real_inner_smul_right, ← mul_add]
    exact mul_le_mul_of_nonneg_left
      (example29_39_quadratic_subgradient hA_symm hA_psd u p y) ν.2.le
  change (⟪y - p, z - p⟫_ℝ : EReal) + ((ν : ℝ) : EReal) *
    ((example29_39_quadratic A u p : ℝ) : EReal) ≤
      ((ν : ℝ) : EReal) * ((example29_39_quadratic A u y : ℝ) : EReal)
  exact_mod_cast hreal

section QuadraticLowerLevelSet

variable (A : Matrix (Fin N) (Fin N) ℝ) (u z : EuclideanSpace ℝ (Fin N)) {ζ : ℝ}

local notation "f" => example29_39_quadratic A u

/-- The Example 29.39 quadratic lower level set is Chebyshev under the source assumptions, so the
canonical projection point `P[C, hC] z` is available on the Chapter 29 lower-level-set owner
surface. -/
theorem example29_39_lowerLevelSet_isChebyshev
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef)
    (hζ :
      ζ ∈ Set.Ioo (sInf (Set.range f)) (f z)) :
    IsChebyshev (lowerLevelSet (example29_39_quadratic A u).toEReal.asEReal ζ) := by
  have hΓ := example29_39_quadratic_mem_gammaZero hA_symm hA_psd u
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hζ.1
  exact isChebyshev_of_nonempty_isClosed_convex ⟨y, EReal.coe_le_coe_iff.2 hy.le⟩
    ((lowerSemicontinuous_iff_isClosed_lowerLevelSet _).1 hΓ.1 ζ)
    (convex_lowerLevelSet_asEReal_of_mem_gammaZero hΓ ζ)

variable {A u z} in
/-- Helper for Example 29.39: the level `ζ` satisfies the hypothesis of Proposition 29.37. -/
private lemma example29_39_level_mem (hζ : ζ ∈ Set.Ioo (sInf (Set.range f)) (f z)) :
    (ζ : EReal) ∈ Set.Ioo (sInf (Set.range (f).toEReal.asEReal)) ((f).toEReal.asEReal z) := by
  obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hζ.1
  exact ⟨(sInf_le (Set.mem_range_self y)).trans_lt (EReal.coe_lt_coe_iff.2 hy),
    EReal.coe_lt_coe_iff.2 hζ.2⟩

/-- Helper for Example 29.39: a finite function has every level set in the interior of its
domain. -/
private lemma example29_39_lowerLevelSet_subset (ζ : ℝ) :
    lowerLevelSet (f).toEReal.asEReal ζ ⊆ interior (effectiveDomain (f).toEReal) := by
  rw [Function.effectiveDomain_toEReal, interior_univ]
  exact Set.subset_univ _

/-- Example 29.39 (1): for the quadratic function
`f(x) = (1 / 2) ⟪x, A x⟫ + ⟪x, u⟫` with symmetric positive semidefinite matrix `A`,
if `ζ ∈ ]inf f(ℝ^N), f(z)[` and `C = lev_{≤ ζ} f`, then the metric projection of `z`
onto `C` lies on the level set `f = ζ` and is given by the resolvent formula
`(Id + ν̄ A)⁻¹ (z - ν̄ u)` for some `ν̄ ∈ ℝ_{++}`. -/
theorem exists_posReal_projectionPoint_eq_level_and_matrix_inverse
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef)
    (hζ : ζ ∈ Set.Ioo (sInf (Set.range f)) (f z)) :
    ∃ νbar : PosReal,
      let C := lowerLevelSet (example29_39_quadratic A u).toEReal.asEReal ζ
      f (P[C, example29_39_lowerLevelSet_isChebyshev A u z hA_symm hA_psd hζ] z) = ζ ∧
        P[C, example29_39_lowerLevelSet_isChebyshev A u z hA_symm hA_psd hζ] z =
          WithLp.toLp 2 ((((1 : Matrix (Fin N) (Fin N) ℝ) + (νbar : ℝ) • A)⁻¹).mulVec
            (z - (νbar : ℝ) • u)) := by
  have hΓ := example29_39_quadratic_mem_gammaZero hA_symm hA_psd u
  have hζ' := example29_39_level_mem hζ
  have hsub := example29_39_lowerLevelSet_subset A u ζ
  obtain ⟨ν, hν⟩ :=
    exists_posReal_prox_eq_level_of_lowerLevelSet_subset_interior_effectiveDomain hΓ hζ' hsub
  have hproj := projectionPoint_lowerLevelSet_eq_prox_of_prox_eq_level hΓ hζ' hsub hν
    (example29_39_lowerLevelSet_isChebyshev A u z hA_symm hA_psd hζ)
  refine ⟨ν, ?_, ?_⟩
  · rw [hproj]
    exact EReal.coe_injective hν
  · rw [hproj]
    exact prox_example29_39_quadratic hA_symm hA_psd u z ν

/-- Example 29.39 (2): with the same quadratic data and lower level set
`C = lev_{≤ ζ} f`, any vector `x` satisfying the system
`f(x) = ζ` and `x = (Id + ν̄ A)⁻¹ (z - ν̄ u)` for some `ν̄ ∈ ℝ_{++}` must
coincide with the metric projection of `z` onto `C`; hence that system has a
unique solution in `x`. -/
theorem eq_projectionPoint_of_eq_level_and_matrix_inverse
    (hA_symm : A.IsSymm) (hA_psd : A.PosSemidef)
    (hζ : ζ ∈ Set.Ioo (sInf (Set.range f)) (f z))
    {νbar : PosReal} {x : EuclideanSpace ℝ (Fin N)}
    (hx_level : f x = ζ)
    (hx_inverse :
      x =
        WithLp.toLp 2 ((((1 : Matrix (Fin N) (Fin N) ℝ) + (νbar : ℝ) • A)⁻¹).mulVec
          (z - (νbar : ℝ) • u))) :
    x =
      P[lowerLevelSet (example29_39_quadratic A u).toEReal.asEReal ζ,
        example29_39_lowerLevelSet_isChebyshev A u z hA_symm hA_psd hζ] z := by
  have hΓ := example29_39_quadratic_mem_gammaZero hA_symm hA_psd u
  have hx := hx_inverse.trans (prox_example29_39_quadratic hA_symm hA_psd u z νbar).symm
  have hν : (f).toEReal.asEReal (Prox[νbar, (f).toEReal, hΓ] z) = (ζ : EReal) := by
    rw [← hx]
    exact EReal.coe_eq_coe_iff.2 hx_level
  exact hx.trans (projectionPoint_lowerLevelSet_eq_prox_of_prox_eq_level hΓ
    (example29_39_level_mem hζ) (example29_39_lowerLevelSet_subset A u ζ) hν _).symm

end QuadraticLowerLevelSet

end
