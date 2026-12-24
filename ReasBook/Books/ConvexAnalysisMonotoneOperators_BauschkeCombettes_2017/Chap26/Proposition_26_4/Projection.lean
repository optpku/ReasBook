/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap26.Proposition_26_4.DiagonalGeometry

open scoped BigOperators InnerProductSpace Pointwise Set SetValuedOperator

universe u

noncomputable section

section Proposition264Projection

variable {m : ℕ}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "ProductSpace" => lp (fun _ : Fin m ↦ H) 2

/-- The diagonal submodule is closed because it is the intersection of the coordinate equalizers
`{x | x i = x j}`. -/
theorem isClosed_diagonalSubmodule :
    IsClosed ((diagonalSubmodule : Submodule ℝ ProductSpace) : Set ProductSpace) := by
  have htwo : (2 : ENNReal) ≠ 0 := by
    norm_num
  rw [show ((diagonalSubmodule : Submodule ℝ ProductSpace) : Set ProductSpace) =
      ⋂ i : Fin m, ⋂ j : Fin m, {x : ProductSpace | x i = x j} by
      ext x
      simp [mem_diagonalSubmodule_iff]]
  refine isClosed_iInter fun i ↦ ?_
  refine isClosed_iInter fun j ↦ ?_
  have hcont_i : Continuous fun x : ProductSpace ↦ x i := by
    refine (LipschitzWith.mk_one ?_).continuous
    intro x y
    simpa [dist_eq_norm] using
      (lp.norm_apply_le_norm htwo (x - y) i)
  have hcont_j : Continuous fun x : ProductSpace ↦ x j := by
    refine (LipschitzWith.mk_one ?_).continuous
    intro x y
    simpa [dist_eq_norm] using
      (lp.norm_apply_le_norm htwo (x - y) j)
  exact isClosed_eq
    hcont_i
    hcont_j

/-- Helper for Proposition 26.4: the coordinate sum of `diagonalPoint x` is `(m : ℝ) • x`. -/
theorem sum_diagonalPoint (x : H) :
    ∑ i : Fin m, diagonalPoint x i = (m : ℝ) • x := by
  -- The diagonal family is constant, so its finite sum is `m` copies of `x`.
  simp [diagonalPoint, Finset.sum_const, Nat.cast_smul_eq_nsmul]

section Projection

variable [CompleteSpace H]

/-- The diagonal submodule of a finite Hilbert product admits an orthogonal projection. -/
instance diagonalSubmodule_hasOrthogonalProjection :
    (diagonalSubmodule : Submodule ℝ ProductSpace).HasOrthogonalProjection := by
  -- Local instance justification (complete_space): `HasOrthogonalProjection.ofCompleteSpace`
  -- needs completeness of the diagonal submodule, obtained from its closedness in the ambient
  -- complete space.
  letI : CompleteSpace (diagonalSubmodule : Submodule ℝ ProductSpace) :=
    isClosed_diagonalSubmodule.completeSpace_coe
  exact
    Submodule.HasOrthogonalProjection.ofCompleteSpace
      (diagonalSubmodule : Submodule ℝ ProductSpace)

/-- Clause (3) of Proposition 26.4: the orthogonal projection onto the diagonal submodule is
the constant family with value `(m : ℝ)⁻¹ • ∑ i, x i`. -/
theorem starProjection_diagonalSubmodule_eq_diagonalPoint_average
    (x : ProductSpace) :
    diagonalSubmodule.starProjection x =
      diagonalPoint ((m : ℝ)⁻¹ • ∑ i, x i) := by
  let p : ProductSpace := diagonalPoint ((m : ℝ)⁻¹ • ∑ i, x i)
  have hp_mem : p ∈ (diagonalSubmodule : Submodule ℝ ProductSpace) := by
    -- The candidate projection is visibly diagonal.
    change diagonalPoint ((m : ℝ)⁻¹ • ∑ i, x i) ∈
      (diagonalSubmodule : Submodule ℝ ProductSpace)
    simp
  have hsum_p : ∑ i, p i = ∑ i, x i := by
    -- The coordinate sum of the diagonal average recovers the original total sum.
    calc
      ∑ i, p i = (m : ℝ) • ((m : ℝ)⁻¹ • ∑ i, x i) := by
        simpa [p] using sum_diagonalPoint (m := m) (H := H) ((m : ℝ)⁻¹ • ∑ i, x i)
      _ = ∑ i, x i := by
        by_cases hm : m = 0
        · subst hm
          simp
        · simp [smul_smul, Nat.cast_ne_zero.mpr hm]
  have hres_orth :
      x - p ∈ (((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
        Submodule ℝ ProductSpace)) := by
    -- The residual has zero coordinate sum, so clause (i) places it in `Dᗮ`.
    have hres_sum : ∑ i, (x - p) i = (0 : H) := by
      change ∑ i : Fin m, (x i - p i) = 0
      calc
        ∑ i : Fin m, (x i - p i) = ∑ i, x i - ∑ i, p i := by
          rw [Finset.sum_sub_distrib]
        _ = 0 := by
          exact sub_eq_zero.mpr hsum_p.symm
    have hsumZero : x - p ∈ sumZeroSubmodule := by
      simpa [sumZeroSubmodule] using hres_sum
    simpa [diagonalSubmodule_orthogonal_eq_sumZeroSubmodule] using hsumZero
  -- Uniqueness of orthogonal projection identifies the diagonal average as `P_D x`.
  simpa [p] using
    (diagonalSubmodule : Submodule ℝ ProductSpace).eq_starProjection_of_mem_orthogonal
      hp_mem hres_orth

/-- Clause (4) of Proposition 26.4: the orthogonal projection onto the orthogonal complement of the
diagonal submodule subtracts the diagonal average from each coordinate. -/
theorem starProjection_orthogonal_diagonalSubmodule_eq_sub_diagonalPoint_average
    (x : ProductSpace) :
    ((((diagonalSubmodule : Submodule ℝ ProductSpace)ᗮ :
        Submodule ℝ ProductSpace)).starProjection x) =
      x - diagonalPoint ((m : ℝ)⁻¹ • ∑ i, x i) := by
  -- The orthogonal-complement projection is the residual after subtracting `P_D x`.
  rw [((diagonalSubmodule : Submodule ℝ ProductSpace).starProjection_orthogonal_val x)]
  simp [starProjection_diagonalSubmodule_eq_diagonalPoint_average]

end Projection

end Proposition264Projection
