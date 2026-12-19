/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Exercise_1_5
import ReasLib.Analysis.Matrix.LeastSquares
import Mathlib.Tactic.Recall

noncomputable section

namespace Matrix

open LinearMap

variable {m n : Type} [Fintype m] [Fintype n]

local instance (α : Type) : DecidableEq α := Classical.decEq α

#check @_root_.Matrix.leastSquaresResidual

#check @_root_.Matrix.IsLeastSquaresSolution

#check @_root_.Matrix.leastSquaresSolutionSet

#check @_root_.Matrix.IsMinimalLeastSquaresSolution

/-- Helper for Chapter01 Theorem 1.2.7: `EuclideanSpace.single` does not depend on the chosen
`DecidableEq` instance on the index type. -/
private lemma euclideanSingle_eq_of_decidableEq
    {ι : Type} (d₁ d₂ : DecidableEq ι) (j : ι) (c : ℂ) :
    @EuclideanSpace.single ι ℂ _ d₁ j c = @EuclideanSpace.single ι ℂ _ d₂ j c := by
  -- Compare both point-mass vectors coordinatewise.
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [hk]

/-- Helper for Chapter01 Theorem 1.2.7: unfolding `A⁺` identifies each pseudoinverse entry with
the corresponding coordinate of the canonical least-norm preimage of a basis vector. -/
private lemma pseudoinverseEntry_eq_projectedSinglePreimageCoord
    (A : Matrix m n ℂ) (i : n) (j : m) :
    A⁺ i j =
      ((((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
          ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
          ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto
            (EuclideanSpace.single j (1 : ℂ))) : (Matrix.toEuclideanLin A).kerᗮ) :
          EuclideanSpace ℂ n) i) := by
  -- Unfold the owner once, then normalize the basis vector across the definitional `DecidableEq`.
  classical
  simpa [Matrix.pseudoinverse] using
    (rfl :
      A⁺ i j =
        ((((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
            ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
            ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto
              (EuclideanSpace.single j (1 : ℂ))) : (Matrix.toEuclideanLin A).kerᗮ) :
            EuclideanSpace ℂ n) i))

/-- Helper for Chapter01 Theorem 1.2.7: `Matrix.pseudoinverseMulVec A b` is the canonical
least-norm preimage of the range projection of `b`. -/
lemma pseudoinverseMulVec_eq_projectedPreimage
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    Matrix.pseudoinverseMulVec A b =
      ((((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
          ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
          ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b) :
          (Matrix.toEuclideanLin A).kerᗮ) : EuclideanSpace ℂ n)) := by
  let F : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n := (A⁺).toEuclideanLin
  let G : EuclideanSpace ℂ m →ₗ[ℂ] EuclideanSpace ℂ n :=
    (((Matrix.toEuclideanLin A).kerᗮ).subtype) ∘ₗ
      ((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
        ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm.toLinearMap ∘ₗ
        ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto.toLinearMap))
  have hsingle :
      ∀ j : m, F (EuclideanSpace.single j (1 : ℂ)) = G (EuclideanSpace.single j (1 : ℂ)) := by
    intro j
    ext i
    -- Compare the two linear maps on the standard basis vectors.
    calc
      F (EuclideanSpace.single j (1 : ℂ)) i = A⁺ i j := by
        simp [F, Matrix.toEuclideanLin_apply, EuclideanSpace.ofLp_single, Matrix.mulVec_single,
          PiLp.toLp_apply]
      _ =
          ((((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
              ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
              ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto
                (EuclideanSpace.single j (1 : ℂ))) : (Matrix.toEuclideanLin A).kerᗮ) :
              EuclideanSpace ℂ n) i) :=
        pseudoinverseEntry_eq_projectedSinglePreimageCoord A i j
      _ = G (EuclideanSpace.single j (1 : ℂ)) i := by
        simp [G]
  have hsum :
      ∀ x : EuclideanSpace ℂ m,
        x = ∑ j : m, x j • EuclideanSpace.single j (1 : ℂ) := by
    intro x
    ext k
    -- Every vector is the sum of its coordinates against the standard basis.
    symm
    simpa [Pi.single_apply] using congrArg (fun v : m → ℂ => v k)
      (Pi.sum_single_apply (v := fun j : m => x.ofLp j))
  -- Since both sides are linear and agree on the standard basis, they agree everywhere.
  calc
    Matrix.pseudoinverseMulVec A b = F b := rfl
    _ = G b := by
      rw [hsum b]
      simp [F, G, hsingle, map_sum]
    _ =
        ((((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
            ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
            ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b) :
            (Matrix.toEuclideanLin A).kerᗮ) : EuclideanSpace ℂ n)) := by
      simp [G]

/-- The source vector `A⁺ b = Matrix.pseudoinverseMulVec A b` lies in
`(Matrix.toEuclideanLin A).kerᗮ`. -/
theorem pseudoinverseMulVec_mem_ker_orthogonal (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    Matrix.pseudoinverseMulVec A b ∈ (Matrix.toEuclideanLin A).kerᗮ := by
  -- Rewrite to the canonical kernel-complement preimage.
  rw [pseudoinverseMulVec_eq_projectedPreimage]
  exact ((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
    ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).symm
    ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b)).property

/-- Applying `Matrix.toEuclideanLin A` to `A⁺ b = Matrix.pseudoinverseMulVec A b` recovers the
orthogonal projection of `b` onto `(Matrix.toEuclideanLin A).range`. -/
theorem toEuclideanLin_pseudoinverseMulVec (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) :
    Matrix.toEuclideanLin A (Matrix.pseudoinverseMulVec A b) =
      (Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b := by
  -- Rewrite to the explicit least-norm preimage and apply the forward equivalence.
  rw [pseudoinverseMulVec_eq_projectedPreimage]
  exact congrArg Subtype.val
    ((LinearMap.kerComplementEquivRange (Matrix.toEuclideanLin A)
      ((Matrix.toEuclideanLin A).ker.isCompl_orthogonal.symm)).apply_symm_apply
      ((Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b))

recall _root_.Matrix.isLeastSquaresSolution_iff_image_eq_rangeProjection (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) (x : EuclideanSpace ℂ n) :
    IsLeastSquaresSolution A b x ↔
      Matrix.toEuclideanLin A x =
        (Matrix.toEuclideanLin A).range.orthogonalProjectionOnto b

recall _root_.Matrix.sub_pseudoinverseMulVec_mem_ker_of_isLeastSquaresSolution (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m) {x : EuclideanSpace ℂ n}
    (hx : IsLeastSquaresSolution A b x) :
    x - Matrix.pseudoinverseMulVec A b ∈ (Matrix.toEuclideanLin A).ker

#check @_root_.Matrix.norm_pseudoinverseMulVec_le_of_isLeastSquaresSolution

#check @_root_.Matrix.pseudoinverseMulVec_isMinimalLeastSquaresSolution

#check @_root_.Matrix.eq_pseudoinverseMulVec_iff_isMinimalLeastSquaresSolution

/-- A vector is a minimal least-squares solution exactly when it equals the source pseudoinverse
image `A⁺ b = Matrix.pseudoinverseMulVec A b`. -/
theorem isMinimalLeastSquaresSolution_iff_eq_pseudoinverseMulVec
    (A : Matrix m n ℂ) (b : EuclideanSpace ℂ m)
    (x : EuclideanSpace ℂ n) :
    IsMinimalLeastSquaresSolution A b x ↔
      x = Matrix.pseudoinverseMulVec A b := by
  simpa using
    (eq_pseudoinverseMulVec_iff_isMinimalLeastSquaresSolution A b x).symm

end Matrix
