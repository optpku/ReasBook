/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.UnitaryGroup
import ReasLib.Analysis.Matrix.Diag
import ReasLib.Analysis.Matrix.Pseudoinverse
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.Recall

open scoped Matrix

noncomputable section

-- This file owns the project's canonical matrix-valued Moore-Penrose pseudoinverse over an
-- `RCLike` scalar. Exercise 1.5 and Theorem 1.2.7 reuse its `ℂ` specialization.

namespace Matrix

open LinearMap

local instance (α : Type) : DecidableEq α := Classical.decEq α

#check @_root_.Matrix.pseudoinverse


#check @_root_.Matrix.pseudoinverseMulVec

recall _root_.Matrix.pseudoinverseMulVec_eq_toEuclideanLin_pseudoinverse {𝕜 m n : Type} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m) :
    pseudoinverseMulVec A b = (A⁺).toEuclideanLin b

#check @_root_.Matrix.IsRectangularDiagonal

#check @_root_.Matrix.IsSingularValueDecomposition

/-- Helper for Chapter01 Exercise 1.5: a zero diagonal entry forces the whole matching row of a
rectangular diagonal matrix to vanish. -/
lemma row_eq_zero_of_isRectangularDiagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    ∀ l : Fin n, D j l = 0 := by
  intro l
  by_cases hl : l.1 = j.1
  · -- On the diagonal, the matching column is uniquely determined by the shared index.
    have hli : l = i := Fin.ext (hl.trans hij.symm)
    simpa [hli] using hD
  · -- Off the diagonal, the rectangular-diagonal hypothesis already gives the vanishing.
    exact hdiag j l (by
      intro hjl
      exact hl hjl.symm)

/-- Helper for Chapter01 Exercise 1.5: a nonzero diagonal entry gives an explicit preimage of the
corresponding standard basis vector in the range of `D.toEuclideanLin`. -/
lemma single_mem_range_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    EuclideanSpace.single j (1 : ℂ) ∈ D.toEuclideanLin.range := by
  refine ⟨EuclideanSpace.single i ((D j i)⁻¹ : ℂ), ?_⟩
  -- The diagonal preimage is the corresponding reciprocal basis vector.
  rw [Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single,
    ← EuclideanSpace.toLp_single j (1 : ℂ)]
  congr 1
  ext k
  by_cases hk : k = j
  · -- On the matching row, the diagonal entry survives and cancels with its reciprocal.
    subst hk
    simp [Pi.single_apply, hD]
  · by_cases hki : k.1 = i.1
    · -- Any other row with the same index would equal `j`, contradicting `k ≠ j`.
      exact (hk (Fin.ext (hki.trans hij))).elim
    · -- Off the matching row, the rectangular-diagonal hypothesis kills the entry.
      simp [Pi.single_apply, hk, hdiag k i hki]

/-- Helper for Chapter01 Exercise 1.5: if the matching diagonal entry vanishes, then the
corresponding standard basis vector is orthogonal to the range of `D.toEuclideanLin`. -/
lemma single_mem_range_orthogonal_of_isRectangularDiagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    EuclideanSpace.single j (1 : ℂ) ∈ D.toEuclideanLin.rangeᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases hy with ⟨x, rfl⟩
  -- The whole `j`th row is zero, so every range vector has zero `j`th coordinate.
  have hrow := row_eq_zero_of_isRectangularDiagonal_zero D hdiag hij hD
  have hcoord : (D.toEuclideanLin x) j = 0 := by
    rw [Matrix.toEuclideanLin_apply]
    simp [Matrix.mulVec, dotProduct, hrow]
  -- The basis vector `e_j` is therefore orthogonal to every vector in the range.
  simp [EuclideanSpace.inner_single_right, hcoord]

/-- Helper for Chapter01 Exercise 1.5: the ambient orthogonal projection onto the range of a
rectangular diagonal matrix either fixes the matching basis vector or kills it, according to
whether the corresponding diagonal entry is nonzero. -/
lemma starProjection_single_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) =
      if D j i = 0 then 0 else EuclideanSpace.single j (1 : ℂ) := by
  by_cases hD : D j i = 0
  · -- In the zero branch, `e_j` is orthogonal to the range, so its projection is `0`.
    have hproj :
        D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) = 0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal
      · exact zero_mem _
      · simpa using
          single_mem_range_orthogonal_of_isRectangularDiagonal_zero D hdiag hij hD
    simpa [hD] using hproj
  · -- In the nonzero branch, `e_j` already lies in the range, so projection fixes it.
    have hproj :
        D.toEuclideanLin.range.starProjection (EuclideanSpace.single j (1 : ℂ)) =
          EuclideanSpace.single j (1 : ℂ) :=
      (Submodule.starProjection_eq_self_iff
        (K := D.toEuclideanLin.range)).2
        (single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD)
    simpa [hD] using hproj

/-- Helper for Chapter01 Exercise 1.5: once `e_j` lies in the range, the orthogonal projection
onto the range fixes it. -/
lemma orthogonalProjectionOnto_single_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) =
      ⟨EuclideanSpace.single j (1 : ℂ),
        single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ := by
  -- This basis vector already lies in the range, so projection fixes it.
  simpa using
    D.toEuclideanLin.range.orthogonalProjectionOnto_mem_subspace_eq_self
      ⟨EuclideanSpace.single j (1 : ℂ),
        single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩

/-- Helper for Chapter01 Exercise 1.5: if the matching diagonal entry vanishes, the orthogonal
projection of `e_j` onto the range is zero. -/
lemma orthogonalProjectionOnto_single_eq_zero_of_isRectangularDiagonal_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i = 0) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 := by
  -- Orthogonality to the full range forces the range projection to vanish.
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact single_mem_range_orthogonal_of_isRectangularDiagonal_zero D hdiag hij hD

/-- Helper for Chapter01 Exercise 1.5: `EuclideanSpace.single` does not depend on which
`DecidableEq` instance on `Fin m` is used to build it. -/
lemma single_eq_of_decidableEq {m : ℕ} (d₁ d₂ : DecidableEq (Fin m)) (j : Fin m) (c : ℂ) :
    @EuclideanSpace.single (Fin m) ℂ _ d₁ j c = @EuclideanSpace.single (Fin m) ℂ _ d₂ j c := by
  -- Compare both vectors coordinatewise; the point mass is the same function either way.
  ext k
  by_cases hk : k = j
  · subst hk
    simp [EuclideanSpace.single_apply]
  · simp [EuclideanSpace.single_apply, hk]

/-- Helper for Chapter01 Exercise 1.5: if row `j` has no matching diagonal column at all, then
the range projection of `e_j` is zero. -/
lemma orthogonalProjectionOnto_single_eq_zero_of_isRectangularDiagonal_no_matching_column
    {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {j : Fin m} (hnomatch : ¬ ∃ i0 : Fin n, i0.1 = j.1) :
    D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 := by
  -- Show first that the whole row `j` vanishes, so `e_j` is orthogonal to the range.
  rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [Submodule.mem_orthogonal]
  intro y hy
  rcases hy with ⟨x, rfl⟩
  have hrow : ∀ l : Fin n, D j l = 0 := by
    intro l
    have hjl : j.1 ≠ l.1 := by
      intro hEq
      exact hnomatch ⟨l, hEq.symm⟩
    exact hdiag j l hjl
  have hcoord : (D.toEuclideanLin x) j = 0 := by
    rw [Matrix.toEuclideanLin_apply]
    simp [Matrix.mulVec, dotProduct, hrow]
  -- Once every range vector has zero `j`-th coordinate, it is orthogonal to `e_j`.
  simp [EuclideanSpace.inner_single_right, hcoord]

recall _root_.Matrix.toEuclideanLin_isometry_of_mem_unitaryGroup {n : Type} [Fintype n]
    (V : Matrix n n ℂ) (hV : V ∈ unitaryGroup n ℂ) :
    Isometry (Matrix.toEuclideanLin V)

/-- Helper for Chapter01 Exercise 1.5: `kerComplementEquivRange.symm` is determined by an
explicit preimage once that preimage lies in the chosen kernel complement. -/
lemma LinearMap.kerComplementEquivRange_symm_eq_of_mem_orthogonal_of_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace E]
    (T : E →ₗ[ℂ] F) (hK : IsCompl T.kerᗮ T.ker) (y : T.range) (x : E)
    (hx : x ∈ T.kerᗮ) (hTx : T x = (y : F)) :
    ((kerComplementEquivRange T hK).symm y : T.kerᗮ) = ⟨x, hx⟩ := by
  -- Apply the forward equivalence: both sides map to the same range element `y`.
  apply (kerComplementEquivRange T hK).injective
  have hy :
      (kerComplementEquivRange T hK) ((kerComplementEquivRange T hK).symm y) = y :=
    (kerComplementEquivRange T hK).apply_symm_apply y
  have hx' : (kerComplementEquivRange T hK) ⟨x, hx⟩ = y := by
    -- The explicit candidate already has the prescribed image in the range.
    apply Subtype.ext
    simpa [LinearMap.kerComplementEquivRange_apply_coe] using hTx
  exact hy.trans hx'.symm

/-- Helper for Chapter01 Exercise 1.5: a nonzero diagonal entry sends the reciprocal basis vector
to the matching basis vector in the codomain. -/
lemma toEuclideanLin_single_inv_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) :
    D.toEuclideanLin (EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) =
      EuclideanSpace.single j (1 : ℂ) := by
  -- The reciprocal basis vector isolates the single nonzero diagonal entry in row `j`.
  rw [Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single,
    ← EuclideanSpace.toLp_single j (1 : ℂ)]
  congr 1
  ext k
  by_cases hk : k = j
  · -- On the matching row the diagonal entry cancels with its reciprocal.
    subst hk
    simp [Pi.single_apply, hD]
  · by_cases hki : k.1 = i.1
    · -- Another row with the same index would force `k = j`, contradicting `hk`.
      exact (hk (Fin.ext (hki.trans hij))).elim
    · -- Off the matching row the rectangular-diagonal hypothesis kills the entry.
      simp [Pi.single_apply, hk, hdiag k i hki]

/-- Helper for Chapter01 Exercise 1.5: a reciprocal diagonal basis vector already lies in the
orthogonal complement of the kernel of `D.toEuclideanLin`. -/
lemma single_mem_ker_orthogonal_of_isRectangularDiagonal_nonzero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) (hD : D j i ≠ 0) (c : ℂ) :
    EuclideanSpace.single i c ∈ (D.toEuclideanLin).kerᗮ := by
  -- It suffices to show every kernel vector has zero `i`th coordinate.
  rw [Submodule.mem_orthogonal']
  intro x hx
  have hx0 : D.toEuclideanLin x = 0 := by
    simpa [LinearMap.mem_ker] using hx
  have hxj : (D.toEuclideanLin x) j = 0 := by
    simpa using congrArg (fun y => y j) hx0
  have hsum : ∑ l, D j l * x.ofLp l = D j i * x.ofLp i := by
    -- Row `j` only sees the matching column `i`.
    refine Finset.sum_eq_single i ?_ ?_
    · intro l _ hli
      have hjl : j.1 ≠ l.1 := by
        intro hEq
        apply hli
        exact Fin.ext (hEq.symm.trans hij.symm)
      simp [hdiag j l hjl]
    · intro hi
      simp at hi
  have hcoord : x i = 0 := by
    have hxj' : ∑ l, D j l * x.ofLp l = 0 := by
      simpa [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct] using hxj
    rw [hsum] at hxj'
    exact (mul_eq_zero.mp hxj').resolve_left hD
  -- Once the `i`th coordinate is zero, the inner product with the basis vector vanishes.
  simp [EuclideanSpace.inner_single_left, hcoord]

/-- Helper for Chapter01 Exercise 1.5: the least-norm preimage of the projected basis vector is
either zero or the reciprocal matching basis vector. -/
lemma projected_single_preimage_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    {i : Fin n} {j : Fin m} (hij : i.1 = j.1) :
    ((((kerComplementEquivRange D.toEuclideanLin
        (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
        (D.toEuclideanLin.range.orthogonalProjectionOnto
          (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
        EuclideanSpace ℂ (Fin n))) =
      if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ) := by
  by_cases hD : D j i = 0
  · have hproj :
        D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) = 0 :=
      orthogonalProjectionOnto_single_eq_zero_of_isRectangularDiagonal_zero D hdiag hij hD
    -- In the zero branch, the range projection vanishes, so the least-norm preimage is `0`.
    have hsymm :
        ((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (0 : D.toEuclideanLin.range) : (D.toEuclideanLin).kerᗮ) = 0 := by
      simpa using
        (LinearMap.kerComplementEquivRange_symm_eq_of_mem_orthogonal_of_apply
          (T := D.toEuclideanLin) (hK := D.toEuclideanLin.ker.isCompl_orthogonal.symm)
          (y := (0 : D.toEuclideanLin.range)) (x := 0) (by simp) (by simp))
    simpa [hD, hproj] using congrArg Subtype.val hsymm
  · have hproj :
        D.toEuclideanLin.range.orthogonalProjectionOnto (EuclideanSpace.single j (1 : ℂ)) =
          ⟨EuclideanSpace.single j (1 : ℂ),
            single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ :=
      orthogonalProjectionOnto_single_of_isRectangularDiagonal_nonzero D hdiag hij hD
    have hx :
        EuclideanSpace.single i ((D j i)⁻¹ : ℂ) ∈ (D.toEuclideanLin).kerᗮ :=
      single_mem_ker_orthogonal_of_isRectangularDiagonal_nonzero D hdiag hij hD _
    have himage :
        D.toEuclideanLin (EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) =
          EuclideanSpace.single j (1 : ℂ) :=
      toEuclideanLin_single_inv_of_isRectangularDiagonal_nonzero D hdiag hij hD
    -- In the nonzero branch, the explicit reciprocal basis vector has the right image and norm.
    have hsymm :
        ((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            ⟨EuclideanSpace.single j (1 : ℂ),
              single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩ :
            (D.toEuclideanLin).kerᗮ) =
          ⟨EuclideanSpace.single i ((D j i)⁻¹ : ℂ), hx⟩ := by
      exact LinearMap.kerComplementEquivRange_symm_eq_of_mem_orthogonal_of_apply
        (T := D.toEuclideanLin) (hK := D.toEuclideanLin.ker.isCompl_orthogonal.symm)
        (y := ⟨EuclideanSpace.single j (1 : ℂ),
          single_mem_range_of_isRectangularDiagonal_nonzero D hdiag hij hD⟩)
        (x := EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) hx himage
    simpa [hD, hproj] using congrArg Subtype.val hsymm

/-- Helper for Chapter01 Exercise 1.5: unfolding the owner definition identifies a pseudoinverse
entry with the corresponding coordinate of the canonical least-norm preimage. -/
lemma pseudoinverse_entry_eq_projected_single_preimage_coord {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (i : Fin n) (j : Fin m) :
    D⁺ i j =
      ((((kerComplementEquivRange D.toEuclideanLin
          (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (D.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
          EuclideanSpace ℂ (Fin n)) i) := by
  -- Unfold the owner once, then normalize the basis vector across the definitional `DecidableEq`.
  classical
  simp only [Matrix.pseudoinverse]
  rw [single_eq_of_decidableEq
    (d₁ := instDecidableEq_sunYuanOptimizationTheoryMethods (Fin m))
    (d₂ := instDecidableEqFin m) j (1 : ℂ)]
  rfl

/-- Helper for Chapter01 Exercise 1.5: reading the `i`th coordinate of the canonical least-norm
preimage reproduces the reciprocal diagonal formula from `(1.2.54)`. -/
lemma projected_single_preimage_coord_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D)
    (i : Fin n) (j : Fin m) :
    ((((kerComplementEquivRange D.toEuclideanLin
        (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
        (D.toEuclideanLin.range.orthogonalProjectionOnto
          (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
        EuclideanSpace ℂ (Fin n)) i) =
      if h : i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
  by_cases hij : i.1 = j.1
  · -- On the matching diagonal, read off the coordinate from the whole-vector preimage formula.
    have hcoord :
        ((((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
            EuclideanSpace ℂ (Fin n)) i) =
          (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i := by
      exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i)
        (projected_single_preimage_of_isRectangularDiagonal D hdiag hij)
    have hvalue :
        (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i =
          if D j i = 0 then 0 else (D j i)⁻¹ := by
      by_cases hD : D j i = 0
      · simp [hD]
      · simp [hD]
    calc
      ((((kerComplementEquivRange D.toEuclideanLin
          (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (D.toEuclideanLin.range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
          EuclideanSpace ℂ (Fin n)) i) =
          (if D j i = 0 then 0 else EuclideanSpace.single i ((D j i)⁻¹ : ℂ)) i :=
        hcoord
      _ = if D j i = 0 then 0 else (D j i)⁻¹ := hvalue
      _ = if h : i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
        simp [hij]
  · by_cases hmatch : ∃ i0 : Fin n, i0.1 = j.1
    · rcases hmatch with ⟨i0, hi0j⟩
      have hi_ne : i ≠ i0 := by
        intro hii0
        apply hij
        simpa [hii0] using hi0j
      -- A matching column exists, but it is different from `i`, so the `i`th coordinate vanishes.
      have hcoord :
          ((((kerComplementEquivRange D.toEuclideanLin
              (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (D.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℂ (Fin n)) i) =
            (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i := by
        exact congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i)
          (projected_single_preimage_of_isRectangularDiagonal D hdiag hi0j)
      have hvalue :
          (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i = 0 := by
        by_cases hD : D j i0 = 0
        · simp [hD]
        · simp [hD, hi_ne]
      calc
        ((((kerComplementEquivRange D.toEuclideanLin
            (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
            (D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
            EuclideanSpace ℂ (Fin n)) i) =
            (if D j i0 = 0 then 0 else EuclideanSpace.single i0 ((D j i0)⁻¹ : ℂ)) i :=
          hcoord
        _ = 0 := hvalue
        _ = if h : i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0 := by
          simp [hij]
    · -- If no matching column exists at all, both the range projection and its least-norm preimage
      -- are zero, so every coordinate vanishes.
      have hproj :
          D.toEuclideanLin.range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ)) = 0 :=
        orthogonalProjectionOnto_single_eq_zero_of_isRectangularDiagonal_no_matching_column
          D hdiag hmatch
      have hpreimage :
          ((((kerComplementEquivRange D.toEuclideanLin
              (D.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
              (D.toEuclideanLin.range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (D.toEuclideanLin).kerᗮ) :
              EuclideanSpace ℂ (Fin n))) = 0 := by
        -- Rewrite the projected target to `0`, then use uniqueness of the kernel-complement preimage.
        rw [hproj]
        simpa using congrArg Subtype.val
          (LinearMap.kerComplementEquivRange_symm_eq_of_mem_orthogonal_of_apply
            (T := D.toEuclideanLin) (hK := D.toEuclideanLin.ker.isCompl_orthogonal.symm)
            (y := (0 : D.toEuclideanLin.range)) (x := 0) (by simp) (by simp))
      simpa [hij] using congrArg (fun x : EuclideanSpace ℂ (Fin n) => x i) hpreimage

recall _root_.Matrix.pseudoinverse_apply_of_isRectangularDiagonal {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℂ) (hdiag : IsRectangularDiagonal D) (i : Fin n) (j : Fin m) :
    D⁺ i j = if h : i.1 = j.1 then if D j i = 0 then 0 else (D j i)⁻¹ else 0

#check @_root_.Matrix.pseudoinverseMulVec_eq_projected_preimage
example {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    pseudoinverseMulVec A b =
      ((((kerComplementEquivRange A.toEuclideanLin
          (A.toEuclideanLin.ker.isCompl_orthogonal.symm)).symm
          (A.toEuclideanLin.range.orthogonalProjectionOnto b) :
          (A.toEuclideanLin).kerᗮ) : EuclideanSpace ℂ (Fin n))) := by
  apply _root_.Matrix.pseudoinverseMulVec_eq_projected_preimage <;> assumption

#check @_root_.Matrix.pseudoinverseMulVec_mem_orthogonal_kernel
example {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    pseudoinverseMulVec A b ∈ (A.toEuclideanLin).kerᗮ := by
  apply _root_.Matrix.pseudoinverseMulVec_mem_orthogonal_kernel <;> assumption

#check @_root_.Matrix.toEuclideanLin_pseudoinverseMulVec_eq_range_projection
example {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (b : EuclideanSpace ℂ (Fin m)) :
    A.toEuclideanLin (pseudoinverseMulVec A b) =
      A.toEuclideanLin.range.orthogonalProjectionOnto b := by
  apply _root_.Matrix.toEuclideanLin_pseudoinverseMulVec_eq_range_projection <;> assumption

recall _root_.Matrix.toEuclideanLin_mul_conjTranspose_apply_of_mem_unitaryGroup {n : Type} [Fintype n]
    (U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    U.toEuclideanLin ((Uᴴ).toEuclideanLin x) = x

recall _root_.Matrix.conjTranspose_toEuclideanLin_apply_of_mem_unitaryGroup {n : Type} [Fintype n]
    (U : Matrix n n ℂ) (hU : U ∈ unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) :
    (Uᴴ).toEuclideanLin (U.toEuclideanLin x) = x

#check @_root_.Matrix.pseudoinverseMulVec_mul_unitary_left

#check @_root_.Matrix.pseudoinverseMulVec_mul_unitary_right

#check @_root_.Matrix.pseudoinverse_eq_mul_pseudoinverse_of_singularValueDecomposition

end Matrix
